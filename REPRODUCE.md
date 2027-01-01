# Reproduction and proof map

[Paper](paper/paper.pdf) · [Proof](PrefixOrders.lean) · [English](README.md) · [中文](README.zh.md)

Run the commands below from the root of a clean copy, with LF text files. The checksum list covers the distributed files except the list itself.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/verify_experiments.py
~~~

The second command needs only standard-library Python. The reference transcript was produced with CPython 3.13.7. It includes fixed-seed sampling. Use that version if a different Python implementation changes the sample stream. Arithmetic and objective values are integers. No model, GPU, external dataset or network access is needed for the counts.

## Lean and Mathlib

Use Lean **4.33.1** (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), its `leanchecker`, Python 3.10+ and prebuilt Mathlib at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The dependency revisions for this check are given below. No compiled objects are shipped. In an environment where `lean` and `leanchecker` are on PATH and LEAN_PATH includes the built Mathlib dependencies, run

~~~sh
python3 -B checks/verify_lean.py
~~~

An alternative with an existing Lake project at those versions is to save the absolute path to this repository as `PROJECT`, go to that Lake project's root, and run `lake env python3 -B "$PROJECT/checks/verify_lean.py"`. The verifier resolves import paths before entering its temporary directory. It does not download packages.

The [script](checks/verify_lean.py) checks the statement and source hashes, compiles a fresh object with automatic implicit variables disabled, audits 37 declarations, then runs `leanchecker -v PrefixOrders` on that module. It checks the [positive controls](checks/Control.lean) and expects exactly five type mismatches in the [intentionally invalid input](checks/Reject.lean.in). The five tests offer an upper bound alone, a result for a single order alone, an instance chosen after the layout, cost 14 for a shared layout of cost 13, and a transfer statement in place of the separate minima statement. These are rejection tests for the interface. They do not assess whether the definitions represent the intended problem. A successful run ends in `PASS` after the expected diagnostics.

The [Lean record](records/lean.txt) is a transcript with local paths removed. Object hashes and wall times are diagnostic and may vary. The three reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. Replay adds this module to its already built imports using Lean's checker. There is no claim of rechecking the imported libraries or using a second kernel implementation.

### What to inspect

Read the statement block first. The initial 2,204 bytes, through the original `Claim` section, have SHA-256 `1026677f3587ff5096529e6c7ec6ab5db2010d4bb8bc6ca86374eaa22e104a09`. The complete statement block before the Basic section has SHA-256 `92297862729db254244fb233bbf42034406a9341f0c8276610a733c8e084cdee`.

| Paper | Lean declarations in the OrderMenus namespace | Meaning |
|---|---|---|
| Section 1 | [Batch through Claim](PrefixOrders.lean#L26-L59) | Nonempty family, size exactly k, one common set of at most L full permutations, per-request filtering, single union of ordered nonempty prefixes |
| Section 1 | [Best through RatioClaim](PrefixOrders.lean#L98-L134) | Attainment, positivity, comparison of minima, universal upper bound and existential hard batch |
| Section 3 | [tree_of_layout and cut](PrefixOrders.lean#L248-L450) | Excess weight, fork charge, bottom-up partition accounting |
| Section 3 | [Covers through common_menus](PrefixOrders.lean#L451-L887) | One shared distribution, collision count, additive covers, smaller suffix menu, rounding, upper constant 256 |
| Section 4 | [next_petal and few_hits](PrefixOrders.lean#L888-L1128) | Finite simultaneous packing over suffix tests |
| Section 4 | [early through lower](PrefixOrders.lean#L1129-L1585) | Filtered prefixes, private tags, injection into the shared trie, finite witness and lower constant 4096 |
| Section 5 | [by_count and by_batch](PrefixOrders.lean#L1603-L1840) | Preservation of heavy prefixes, cost bound by request count and two-sided bounds with a cap |
| Section 5 | [improve through sharp](PrefixOrders.lean#L1841-L2226) | Strict improvement of a pair holding other paths fixed, last-symbol conflict and sharp batch example |
| Theorems 1 and 2 | [minima, ratios and acceptance checks](PrefixOrders.lean#L2227-L2348) | Both optimum prices, all positive parameters, matching lower instances, exactness threshold |

The primary endpoint is `OrderMenus.acceptedRatios : OrderMenus.RatioClaim`. Its uncapped upper factor is $256(1+k/B)$ and the lower witness has ratio at least $(1+k/B)/4096$. Here $B=1+\lfloor\log_2 L\rfloor$. With the cap the upper constant is 256 and the lower denominator is 8192. The statement uses natural cross products with denominator $BL$ and numerator $BL+\min\{kL,NB\}$. The separate transfer endpoints `accepted` and `acceptedCapped` allow a single looser constant in both directions. The full count estimate is `by_count`, and the strict example is `acceptedSharp`.

For a paper-to-formal check, observe that the menu existential precedes the per-request choice. Layout functions outside the batch are irrelevant. The nonempty batch makes even a size-capped menu nonempty. The lower bound fixes the universe and batch before considering every possible menu layout. Neither endpoint assumes an oracle for evaluating the optimum. The conversion to a real supremum, $B\le\log_2(2L)<2B$ for every $L\ge 1$, duplicate elimination, the illustrative crossing argument and experimental results remain in the paper or code. The linear single-order result follows separately from the general formal inequalities.

### Revisions used

| Dependency | Git commit |
|---|---|
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` |

## Experimental checks

[Recorded output](records/experiments.txt) is compared line by line. Each program also runs on its own with `python3 -B`.

- [exact.py](experiments/exact.py) computes Table 1 by first-symbol recursion, subset dynamic programming, exhaustive bipartition for separate trees and a symmetry-reduced two-order search. In a deletion example the displayed mask uses bit i for the request missing symbol i, with a set bit selecting the second order. Crossing and pair examples attain the free lower bound by explicit menus. The small-universe test uses direct permutation enumeration. The three-field example tests six common column orders and all $6^6$ row-by-row choices, then matches the free optimum with a single value priority.
- [layouts.py](experiments/layouts.py) computes Table 2, including the number of orders actually used. For each of the last two families it runs seeds 0 through 31 at each listed budget. The summary prints minimum, sum divided by 32, maximum, largest number of selected orders, maximum active levels, total retained core symbols across forks and runs, and the all-one-color cost. Each selected path is reconstructed as a permutation of the full universe before restriction. The finite sample has no role in the expectation proof.
- [packing.py](experiments/packing.py) considers every pair of three-element tails from 12 public symbols. It recomputes the number of hits independently of the weights. It also checks request identification on 272 possible deep symbol sets and counts 24 charged prefixes for one worst test. The scaled test has different parameters from the general witness.

See [paper build and PDF checks](paper/BUILD.md) for the pinned, separately obtained style. [Licenses and attribution](NOTICE.md) specify file coverage.
