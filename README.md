# How Many Global Orders Suffice for Prefix Sharing?

**English** · [简体中文](README.zh.md)

A prefix cache can reuse an initial sequence of documents. How much extra work can a batch require if each request must follow one of $L$ common orders? For $k$ distinct equal-length chunks per request, the worst ratio to freely reordering each request is **$\Theta(1+k/\log(2L))$**. This holds even when the entire batch is available before the orders are chosen.

[English paper](paper/paper.pdf) · [Lean 4 proof](PrefixOrders.lean) · [Reproduce the results](REPRODUCE.md)

## The result

Each order permutes all chunks. Each request selects one order and skips chunks it does not contain. All words go into **one trie**. Cost counts distinct nonempty prefixes. The ratio compares the two minimum costs on the same batch.

- **One order.** [He, Section 10.1, question 1](https://arxiv.org/pdf/2609.13692v2#page=13) asked whether the worst loss can be linear in $k$. It can. A crossing example gives a short proof.
- **Any number of orders.** One random coloring of the universe per recursion level suffices for the upper bound. A finite construction forces long private suffixes against every possible menu. Without a batch-size cap, a constant worst-case factor requires and is achieved by $\log(2L)=\Omega(k)$.
- **Small batches.** With at most $N$ distinct requests, the worst ratio is $\Theta(1+\min\{k/\log(2L),N/L\})$. Up to $2L+1$ distinct requests the two optima always coincide. With $2L+2$ they can differ for every $k\ge 2L+4$.

## Two checks at six chunks per request

| Batch | Requests | One order | Two orders | Free |
|---|---:|---:|---:|---:|
| Two crossing groups | 10 | 39 | 20 | 20 |
| Delete one of seven | 7 | 27 | 21 | 20 |

These are exact node counts. Another test adds a common symbol to a smaller crossing example. The two-order optimum is 13 on the shared trie. Summing two separately optimized tries gives 14.

~~~sh
python3 -B checks/verify_experiments.py
~~~

The [verification guide](REPRODUCE.md) maps the statements to Lean declarations, gives dependency versions and explains the expected negative tests. [Recorded counts](records/experiments.txt) include a case where the representative heuristic loses to one frequency order.

## Scope and status

The model assumes free reordering and full reuse of exact prefixes. It gives no throughput, latency, memory-capacity or answer-quality guarantee. It leaves efficient optimization from the raw requests open.

This is an independent, AI-assisted research preprint, first release v1.0.0 (2027). AI systems contributed to the proofs, code, tests and manuscript. It has not been peer reviewed. Our literature comparison concerns the cited versions. It cannot establish absolute priority.

[MIT](LICENSE) covers the original programs and Lean sources. The original paper, tables and documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [attribution and exceptions](NOTICE.md).
