import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/- The statement file. The dyadic index b satisfies 2^b ≤ L < 2^(b+1).
   The common ratio scale is (k + b + 1)/(b + 1). -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α]

abbrev Layout (α : Type) := Finset α → List α

def Batch (U : Finset α) (k : ℕ) (R : Finset (Finset α)) : Prop :=
  R.Nonempty ∧ ∀ s ∈ R, s ⊆ U ∧ s.card = k

def Orders (s : Finset α) (w : List α) : Prop :=
  w.Nodup ∧ w.toFinset = s

def Free (R : Finset (Finset α)) (f : Layout α) : Prop :=
  ∀ s ∈ R, Orders s (f s)

def FromMenu (U : Finset α) (L : ℕ) (R : Finset (Finset α)) (g : Layout α) : Prop :=
  ∃ M : Finset (List α), M.card ≤ L ∧ (∀ p ∈ M, Orders U p) ∧
    ∀ s ∈ R, ∃ p ∈ M, g s = p.filter (· ∈ s)

def nodes (w : List α) : Finset (List α) :=
  (range w.length).image fun i => w.take (i+1)

def cost (R : Finset (Finset α)) (f : Layout α) : ℕ :=
  (R.biUnion fun s => nodes (f s)).card

def Upper (C k L b : ℕ) : Prop :=
  ∀ {β : Type} [DecidableEq β] (U : Finset β) (R : Finset (Finset β)),
    Batch U k R → ∀ f, Free R f → ∃ g, FromMenu U L R g ∧
      (b + 1) * cost R g ≤ C * (k + b + 1) * cost R f

def Lower (C k L b : ℕ) : Prop :=
  ∃ (β : Type) (_ : DecidableEq β) (U : Finset β) (R : Finset (Finset β)),
    Batch U k R ∧ ∃ f, Free R f ∧ ∀ g, FromMenu U L R g →
      (k + b + 1) * cost R f ≤ C * (b + 1) * cost R g

def Claim : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k L : ℕ, 1 ≤ k → 1 ≤ L →
    ∃ b : ℕ, 2^b ≤ L ∧ L < 2^(b+1) ∧ Upper C k L b ∧ Lower C k L b

end OrderMenus

/- BatchProblem -/
/- Independently stated extension to batches with at most N distinct requests.
   The numerator B*L + min(k*L,N*B) has denominator B*L, where B = b+1. -/
set_option autoImplicit false
namespace OrderMenus

def scale (k L b N : ℕ) := (b+1)*L + min (k*L) (N*(b+1))

def CappedUpper (C k L b N : ℕ) : Prop :=
  ∀ {β : Type} [DecidableEq β] (U : Finset β) (R : Finset (Finset β)),
    Batch U k R → R.card ≤ N → ∀ f, Free R f → ∃ g, FromMenu U L R g ∧
      ((b+1)*L)*cost R g ≤ C * scale k L b N * cost R f

def CappedLower (C k L b N : ℕ) : Prop :=
  ∃ (β : Type) (_ : DecidableEq β) (U : Finset β) (R : Finset (Finset β)),
    Batch U k R ∧ R.card ≤ N ∧ ∃ f, Free R f ∧ ∀ g, FromMenu U L R g →
      scale k L b N * cost R f ≤ C * ((b+1)*L) * cost R g

def CappedClaim : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k L N : ℕ, 1 ≤ k → 1 ≤ L → 1 ≤ N →
    ∃ b : ℕ, 2^b ≤ L ∧ L < 2^(b+1) ∧ CappedUpper C k L b N ∧ CappedLower C k L b N

end OrderMenus

/- SharpProblem -/
/- Necessity of the batch-size threshold for sufficiently long requests. -/
set_option autoImplicit false
namespace OrderMenus

def SharpClaim : Prop :=
  ∀ k L : ℕ, 1 ≤ L → 2*(L+1)+2 ≤ k →
    ∃ (β : Type) (_ : DecidableEq β) (U : Finset β) (R : Finset (Finset β)),
      Batch U k R ∧ R.card = 2*(L+1) ∧ ∃ f, Free R f ∧
        ∀ g, FromMenu U L R g → cost R f < cost R g

end OrderMenus

/- MinProblem -/
/- Alternative endpoint stated explicitly in terms of attained minima. -/
set_option autoImplicit false
namespace OrderMenus
variable {α : Type} [DecidableEq α]

def Best (R : Finset (Finset α)) (P : Layout α → Prop) (c : ℕ) : Prop :=
  (∃ f, P f ∧ cost R f = c) ∧ ∀ g, P g → c ≤ cost R g

def Optima (U : Finset α) (R : Finset (Finset α)) (L F M : ℕ) : Prop :=
  Best R (Free R) F ∧ Best R (FromMenu U L R) M

/-- For the indicated class of batch sizes, M/F has upper bound
    256*num/den and an instance attaining at least num/(C*den). -/
def Gap (k L : ℕ) (allowed : ℕ → Prop) (num den C : ℕ) : Prop :=
  (∀ {β : Type} [DecidableEq β] (U : Finset β) (R : Finset (Finset β)),
    Batch U k R → allowed R.card → ∀ F M, Optima U R L F M →
      den*M ≤ 256*num*F) ∧
  (∃ (β : Type) (_ : DecidableEq β) (U : Finset β) (R : Finset (Finset β)),
    Batch U k R ∧ allowed R.card ∧
      ∃ F M, Optima U R L F M ∧ num*F ≤ C*den*M)

def RatioClaim : Prop :=
  ∀ k L : ℕ, 1 ≤ k → 1 ≤ L →
    (∀ {β : Type} [DecidableEq β] (U : Finset β) (R : Finset (Finset β)),
      Batch U k R → ∃ F M, Optima U R L F M ∧ 0 < F ∧ F ≤ M ∧
        (R.card ≤ 2*L+1 → M = F)) ∧
    (let B := L.log2+1
     Gap k L (fun _ => True) (k+B) B 4096 ∧
     ∀ N : ℕ, 1 ≤ N →
       Gap k L (fun n => n ≤ N) (B*L + min (k*L) (N*B)) (B*L) 8192) ∧
    (2*L+4 ≤ k →
      ∃ (β : Type) (_ : DecidableEq β) (U : Finset β) (R : Finset (Finset β)),
        Batch U k R ∧ R.card = 2*L+2 ∧ ∃ F M, Optima U R L F M ∧ F < M)

end OrderMenus

/- Basic -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α]

theorem sum_mono {ι : Type} {S : Finset ι} {a b : ι → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self x S)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem sc {ι : Type} (S : Finset ι) (n : ℕ) : ∑ _ ∈ S, n = S.card * n := by
  simp

theorem choose_small {ι : Type} {S : Finset ι} (hne : S.Nonempty)
    {a : ι → ℕ} {n : ℕ} (ha : ∑ i ∈ S, a i ≤ S.card * n) : ∃ i ∈ S, a i ≤ n := by
  by_contra! hn
  have h := sum_mono (S := S) (a := fun _ => n+1) (b := a) hn
  rw [sc, Nat.mul_add, Nat.mul_one] at h
  have := card_pos.mpr hne
  omega

theorem bound_sum {ι : Type} {S : Finset ι} {a : ι → ℕ} {n : ℕ}
    (h : ∀ i ∈ S, a i ≤ n) : ∑ i ∈ S, a i ≤ S.card * n :=
  (sum_mono (b := fun _ => n) h).trans_eq (sc S n)

theorem size_union {ι : Type} {S : Finset ι} {f : ι → Finset α} {n : ℕ}
    (h : ∀ i ∈ S, (f i).card ≤ n) : (S.biUnion f).card ≤ S.card * n :=
  card_biUnion_le.trans (bound_sum h)

theorem Orders.len {s : Finset α} {p : List α} (h : Orders s p) : p.length = s.card := by
  rw [← List.toFinset_card_of_nodup h.1, h.2]

theorem Orders.mem {s : Finset α} {p : List α} (h : Orders s p) (x : α) :
    x ∈ p ↔ x ∈ s := by rw [← h.2, List.mem_toFinset]

theorem Orders.trim {U s : Finset α} {p : List α} (h : Orders U p) (hs : s ⊆ U) :
    Orders s (p.filter (· ∈ s)) := by
  refine ⟨h.1.filter _, ?_⟩
  ext x
  simp only [List.mem_toFinset, List.mem_filter, h.mem, decide_eq_true_eq]
  exact ⟨And.right, fun hx => ⟨hs hx,hx⟩⟩

theorem orderList (s : Finset α) : Orders s s.toList := ⟨nodup_toList _, toList_toFinset _⟩

theorem Orders.join {s t : Finset α} {p q : List α}
    (hp : Orders s p) (hq : Orders t q) (hd : Disjoint s t) :
    Orders (s ∪ t) (p ++ q) := by
  constructor
  · rw [List.nodup_append]
    exact ⟨hp.1, hq.1, fun x hx y hy e => disjoint_left.mp hd ((hp.mem x).mp hx) ((hq.mem x).mp (e.symm ▸ hy))⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_append, hp.mem, hq.mem, mem_union]

theorem FromMenu.free {U : Finset α} {R : Finset (Finset α)} {L k : ℕ} {g : Layout α}
    (hg : FromMenu U L R g) (hR : Batch U k R) : Free R g := by
  obtain ⟨M, -, ord, mem⟩ := hg
  intro s hs
  obtain ⟨p, hp, e⟩ := mem s hs
  rw [e]
  exact (ord _ hp).trim (hR.2 s hs).1

theorem nodes_card (w : List α) : (nodes w).card = w.length := by
  unfold nodes
  rw [card_image_of_injOn, card_range]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have e := congrArg List.length he
  simp only [List.length_take, Nat.min_eq_left hi', Nat.min_eq_left hj'] at e
  omega

theorem node_iff {w p : List α} :
    p ∈ nodes w ↔ ∃ i, 0 < i ∧ i ≤ w.length ∧ w.take i = p := by
  simp only [nodes, mem_image, mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i+1,Nat.succ_pos _,hi,e⟩
  · rintro ⟨_ | i,hi,h,e⟩
    · omega
    · exact ⟨i,h,e⟩

theorem node_take {w p : List α} (hp : p ∈ nodes w) :
    0 < p.length ∧ p.length ≤ w.length ∧ w.take p.length = p := by
  obtain ⟨i, hi, hi', rfl⟩ := node_iff.mp hp
  rw [List.length_take_of_le hi']
  exact ⟨hi, hi', rfl⟩

theorem nodes_append {p q : List α} :
    nodes (p ++ q) ⊆ nodes p ∪ (nodes q).image (p ++ ·) := by
  intro v hv
  obtain ⟨i, hi, hi', rfl⟩ := node_iff.mp hv
  rw [List.length_append] at hi'
  by_cases h : i ≤ p.length
  · rw [List.take_append_of_le_length h]
    exact mem_union_left _ (node_iff.mpr ⟨i,hi,h,rfl⟩)
  · rw [List.take_append, List.take_of_length_le (by omega : p.length ≤ i)]
    exact mem_union_right _ (mem_image.mpr ⟨q.take (i-p.length),
      node_iff.mpr ⟨i-p.length,by omega,by omega,rfl⟩,rfl⟩)

theorem cost_ge {U : Finset α} {R : Finset (Finset α)} {k : ℕ} {f : Layout α}
    (hR : Batch U k R) (hf : Free R f) : k ≤ cost R f := by
  obtain ⟨s,hs⟩ := hR.1
  have h := card_le_card (show nodes (f s) ⊆ R.biUnion (fun r => nodes (f r)) from
    fun _ hp => mem_biUnion.mpr ⟨s,hs,hp⟩)
  rwa [nodes_card, (hf s hs).len, (hR.2 s hs).2] at h

end OrderMenus

/- Tree -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α]

/-- A leaf has excess zero. A fork charges its two children plus a bound
    on the number of labels missing from a common core. -/
inductive Tree (k : ℕ) : Finset (Finset α) → ℕ → Prop
  | leaf (s : Finset α) (hs : s.card = k) : Tree k {s} 0
  | fork {A B : Finset (Finset α)} {u v : ℕ}
      (a : Tree k A u) (b : Tree k B v) (C : Finset α) (h : ℕ)
      (pos : 0 < h) (large : k ≤ C.card + h)
      (core : ∀ s ∈ A ∪ B, C ⊆ s) : Tree k (A ∪ B) (u+v+h)

variable {k w : ℕ} {R : Finset (Finset α)}

theorem Tree.facts (T : Tree k R w) :
    R.Nonempty ∧ (∀ s ∈ R, s.card = k) ∧ (R.biUnion id).card ≤ k+w := by
  induction T with
  | leaf s hs => simp [hs]
  | @fork A B a b _ _ C h pos large core iha ihb =>
    obtain ⟨⟨s,hs⟩, sa, ca⟩ := iha
    obtain ⟨⟨t,ht⟩, sb, cb⟩ := ihb
    refine ⟨⟨s, mem_union_left _ hs⟩, ?_, ?_⟩
    · intro r hr
      exact (mem_union.mp hr).elim (sa r) (sb r)
    · have sub : C ⊆ A.biUnion id ∩ B.biUnion id := by
        intro x hx
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨s, hs, core s (mem_union_left _ hs) hx⟩,
          mem_biUnion.mpr ⟨t, ht, core t (mem_union_right _ ht) hx⟩⟩
      rw [union_biUnion]
      have := card_le_card sub
      have := card_union_add_card_inter (A.biUnion id) (B.biUnion id)
      omega

theorem tree_of_layout {U : Finset α} {f : Layout α} (hb : Batch U k R) (hf : Free R f) :
    ∃ w, Tree k R w ∧ k + w ≤ cost R f := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    obtain ⟨s, hs⟩ := hb.1
    have len : ∀ t ∈ R, (f t).length = k :=
      fun t ht => (hf t ht).len.trans (hb.2 t ht).2
    by_cases same : ∀ t ∈ R, t = s
    · have e : R = {s} := eq_singleton_iff_unique_mem.mpr ⟨hs,same⟩
      exact ⟨0,e.symm ▸ Tree.leaf s (hb.2 s hs).2, by simpa using cost_ge hb hf⟩
    push Not at same
    obtain ⟨t,ht,ne⟩ := same
    have diff : f t ≠ f s := by
      intro eq
      exact ne ((hf t ht).2.symm.trans ((congrArg List.toFinset eq).trans (hf s hs).2))
    let P := fun d : ℕ => ∃ x ∈ R, (f x).take d ≠ (f s).take d
    have hex : ∃ d, P d :=
      ⟨k, t, ht, by rwa [List.take_of_length_le (len t ht).le, List.take_of_length_le (len s hs).le]⟩
    let d := Nat.find hex
    have dle : d ≤ k := Nat.find_min' hex
      ⟨t,ht,by rwa [List.take_of_length_le (len t ht).le, List.take_of_length_le (len s hs).le]⟩
    obtain ⟨z,hz,hz'⟩ : P d := Nat.find_spec hex
    have pos : 0 < d := Nat.pos_of_ne_zero fun dz => hz' (by simp [dz])
    let c := d-1
    have ce : c+1=d := by omega
    have common : ∀ x ∈ R, (f x).take c = (f s).take c := by
      intro x hx
      by_contra hh
      exact Nat.find_min hex (show c < d by omega) ⟨x,hx,hh⟩
    let E := fun x => (f x).take d = (f s).take d
    let A := R.filter E
    let B := R.filter (fun x => ¬ E x)
    have asub : A ⊂ R := ⟨filter_subset _ _, fun e => hz' (mem_filter.mp (e hz)).2⟩
    have bsub : B ⊂ R := ⟨filter_subset _ _, fun e => (mem_filter.mp (e hs)).2 rfl⟩
    have ab : A ∪ B = R := by
      ext x
      simp only [A,B,mem_union,mem_filter]
      tauto
    have sa : s ∈ A := mem_filter.mpr ⟨hs,rfl⟩
    have zb : z ∈ B := mem_filter.mpr ⟨hz,hz'⟩
    obtain ⟨u,tu,cu⟩ := ih A asub ⟨⟨s,sa⟩,fun _ h => hb.2 _ (asub.1 h)⟩
      (fun _ h => hf _ (asub.1 h))
    obtain ⟨v,tv,cv⟩ := ih B bsub ⟨⟨z,zb⟩,fun _ h => hb.2 _ (bsub.1 h)⟩
      (fun _ h => hf _ (bsub.1 h))
    let p := (f s).take c
    have pc : p.length = c := List.length_take_of_le (by rw [len s hs]; omega)
    have core : ∀ y ∈ A ∪ B, p.toFinset ⊆ y := by
      rw [ab]
      intro y hy x hx
      apply ((hf y hy).mem x).mp
      change x ∈ ((f s).take c).toFinset at hx
      rw [← common y hy, List.mem_toFinset] at hx
      exact List.mem_of_mem_take hx
    have card : p.toFinset.card = c :=
      (List.toFinset_card_of_nodup (show p.Nodup from (hf s hs).1.take)).trans pc
    have fork := Tree.fork tu tv p.toFinset (k-c) (by omega) (by omega) core
    rw [ab] at fork
    refine ⟨u+v+(k-c),fork,?_⟩
    let N := fun y => nodes (f y)
    have sub : A.biUnion N ∩ B.biUnion N ⊆ nodes p := by
      intro l hl
      obtain ⟨ha,hb'⟩ := mem_inter.mp hl
      obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp ha
      obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hb'
      obtain ⟨lp,_,ex⟩ := node_take hxl
      obtain ⟨_,_,ey⟩ := node_take hyl
      have ll : l.length ≤ c := by
        by_contra h
        have dl : d ≤ l.length := by omega
        have eq := congrArg (List.take d) (ey.trans ex.symm)
        simp only [List.take_take,Nat.min_eq_left dl] at eq
        exact (mem_filter.mp hy).2 (eq.trans (mem_filter.mp hx).2)
      refine node_iff.mpr ⟨l.length,lp,by omega,?_⟩
      unfold p
      rw [← common x (asub.1 hx), List.take_take, Nat.min_eq_left ll, ex]
    have csub := card_le_card sub
    rw [nodes_card,pc] at csub
    have total := card_union_add_card_inter (A.biUnion N) (B.biUnion N)
    rw [← union_biUnion, ab] at total
    change k+u ≤ (A.biUnion N).card at cu
    change k+v ≤ (B.biUnion N).card at cv
    change _ ≤ (R.biUnion N).card
    omega

end OrderMenus

/- Cut -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {k r a b : ℕ}
  {P : Finset (Finset α) → ℕ → Prop} {R : Finset (Finset α)}

/-- A certificate of cost at most n, closed under unions of batches. -/
structure AdditiveBound (P : Finset (Finset α) → ℕ → Prop) : Prop where
  zero : P ∅ 0
  raise : ∀ {S : Finset (Finset α)} {m n}, P S m → m ≤ n → P S n
  add : ∀ {S T : Finset (Finset α)} {m n}, P S m → P T n → P (S ∪ T) (m+n)

/-- Merge two pending pieces if they fit. Otherwise close the larger piece,
    using its weight and the fork height to pay at least half the threshold. -/
private theorem join_pending (hp : AdditiveBound P)
    {A B : Finset (Finset α)} {u v h : ℕ} {C : Finset α}
    (ta : Tree k A u) (tb : Tree k B v) (ua : u ≤ r) (vb : v ≤ r)
    (pos : 0 < h) (large : k ≤ C.card+h) (core : ∀ s ∈ A ∪ B, C ⊆ s)
    (pa : P A (a+b*u)) (pb : P B (a+b*v)) :
    ∃ Z V m n, A ∪ B = Z ∪ V ∧ Tree k V m ∧ m ≤ r ∧
      2*m+n*(r+1) ≤ 2*(u+v+h) ∧ P Z (n*a+b*(u+v+h-m)) := by
  by_cases fits : u+v+h ≤ r
  · refine ⟨∅,A∪B,u+v+h,0,by simp,Tree.fork ta tb C h pos large core,fits,?_,?_⟩
    · simp
    · simpa using hp.zero
  by_cases cmp : v ≤ u
  · refine ⟨A,B,v,1,rfl,tb,vb,?_,hp.raise pa ?_⟩
    · rw [one_mul]; omega
    · rw [one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega)) _
  · refine ⟨B,A,u,1,union_comm _ _,ta,ua,?_,hp.raise pb ?_⟩
    · rw [one_mul]; omega
    · rw [one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega)) _

private theorem pending (hp : AdditiveBound P)
    (small : ∀ S w, S ⊆ R → Tree k S w → w ≤ r → P S (a + b*w))
    {S : Finset (Finset α)} {w : ℕ} (T : Tree k S w) (sub : S ⊆ R) :
    ∃ F V m n, S = F ∪ V ∧ Tree k V m ∧ m ≤ r ∧
      2*m+n*(r+1) ≤ 2*w ∧ P F (n*a+b*(w-m)) := by
  induction T with
  | leaf s hs => exact ⟨∅,{s},0,0,by simp,Tree.leaf s hs,by omega,by simp,by simpa using hp.zero⟩
  | @fork A B u v _ _ C h pos large core iha ihb =>
    obtain ⟨F,X,x,i,e,tx,xr,cx,px⟩ := iha (Subset.trans subset_union_left sub)
    obtain ⟨G,Y,y,j,f,ty,yr,cy,py⟩ := ihb (Subset.trans subset_union_right sub)
    have xs : X ⊆ A := e.symm ▸ subset_union_right
    have ys : Y ⊆ B := f.symm ▸ subset_union_right
    have both := union_subset_union xs ys
    have txp := small X x (Subset.trans xs (Subset.trans subset_union_left sub)) tx xr
    have typ := small Y y (Subset.trans ys (Subset.trans subset_union_right sub)) ty yr
    obtain ⟨Z,V,m,n,g,tv,mr,cz,pz⟩ := join_pending hp tx ty xr yr pos large
      (fun s hs => core s (both hs)) txp typ
    refine ⟨F∪G∪Z,V,m,i+j+n,?_,tv,mr,?_,hp.raise (hp.add (hp.add px py) pz) ?_⟩
    · rw [e,f,union_assoc (F ∪ G), ← g]
      ac_rfl
    · rw [Nat.add_mul, Nat.add_mul]
      omega
    · have bal : u+v+h-m = (u-x)+(v-y)+(x+y+h-m) := by omega
      rw [bal]
      exact (le_of_eq (by ring))

/-- A linear cost guarantee at weight at most r extends to all weights,
    with at most 1+floor(2w/(r+1)) copies of the fixed charge a. -/
theorem cut (hp : AdditiveBound P) {w : ℕ} (T : Tree k R w)
    (small : ∀ S v, S ⊆ R → Tree k S v → v ≤ r → P S (a + b*v)) :
    P R ((1+2*w/(r+1))*a+b*w) := by
  obtain ⟨F,V,m,n,e,tv,mr,charge,pf⟩ := pending hp small T (Subset.refl R)
  have vs : V ⊆ R := e.symm ▸ subset_union_right
  have pv := small V m vs tv mr
  have hn : n ≤ 2*w/(r+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [e]
  refine hp.raise (hp.add pf pv) ?_
  have hw : w-m+m=w := by omega
  calc
    _ = (1+n)*a+b*(w-m+m) := by ring
    _ ≤ _ := by rw [hw]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end OrderMenus

/- Cover -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α]

/-- To bound cost we may pay for a superset of the trie.
    The labels still available within a subproblem are D. -/
def Covers (M : Finset (List α)) (D : Finset α) (R : Finset (Finset α)) (n : ℕ) : Prop :=
  ∃ P : Finset (List α), P.card ≤ n ∧ ∀ s ∈ R, ∃ p ∈ M,
    nodes (p.filter (· ∈ s ∩ D)) ⊆ P

def Valid (U : Finset α) (L : ℕ) (M : Finset (List α)) : Prop :=
  M.Nonempty ∧ M.card ≤ L ∧ ∀ p ∈ M, Orders U p

variable {U D : Finset α} {R : Finset (Finset α)} {k L a n : ℕ}

theorem covers_additive (M : Finset (List α)) (D : Finset α) :
    AdditiveBound (Covers M D) where
  zero := ⟨∅,by simp,by simp⟩
  raise := by
    rintro S m n ⟨P,h,ok⟩ le
    exact ⟨P,h.trans le,ok⟩
  add := by
    rintro S T m n ⟨P,hp,p⟩ ⟨Q,hq,q⟩
    refine ⟨P ∪ Q,(card_union_le _ _).trans (Nat.add_le_add hp hq),?_⟩
    intro s hs
    rcases mem_union.mp hs with f|f
    · obtain ⟨v,hv,h⟩ := p s f
      exact ⟨v,hv,Subset.trans h subset_union_left⟩
    · obtain ⟨v,hv,h⟩ := q s f
      exact ⟨v,hv,Subset.trans h subset_union_right⟩

theorem Covers.extract {M : Finset (List α)} (hR : Batch U k R)
    (hm : Valid U L M) (h : Covers M U R n) :
    ∃ g, FromMenu U L R g ∧ cost R g ≤ n := by
  classical
  obtain ⟨P,hp,m⟩ := h
  have choices : ∀ s, ∃ p, s ∈ R → p ∈ M ∧ nodes (p.filter (· ∈ s)) ⊆ P := by
    intro s
    by_cases hs : s ∈ R
    · obtain ⟨p,hpm,v⟩ := m s hs
      rw [inter_eq_left.mpr (hR.2 s hs).1] at v
      exact ⟨p,fun _ => ⟨hpm,v⟩⟩
    · exact ⟨[],fun e => (hs e).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice choices
  exact ⟨fun s => (f s).filter (· ∈ s), ⟨M,hm.2.1,hm.2.2,
    fun s hs => ⟨f s, (hf s hs).1,rfl⟩⟩,
    (card_le_card (biUnion_subset.mpr fun s hs => (hf s hs).2)).trans hp⟩

/-- A single finite distribution is used for every batch in a cut. -/
def Avg {ι : Type} [Fintype ι] (M : ι → Finset (List α)) (D : Finset α)
    (R : Finset (Finset α)) (n : ℕ) : Prop :=
  ∃ c : ι → ℕ, (∑ i, c i) ≤ Fintype.card ι * n ∧ ∀ i, Covers (M i) D R (c i)

variable {ι : Type} [Fintype ι] {M : ι → Finset (List α)}

theorem avg_additive (M : ι → Finset (List α)) (D : Finset α) :
    AdditiveBound (Avg M D) where
  zero := ⟨fun _ => 0,by simp,fun i => (covers_additive (M i) D).zero⟩
  raise := by
    rintro S m n ⟨c,h,ok⟩ le
    exact ⟨c,h.trans (Nat.mul_le_mul_left _ le),ok⟩
  add := by
    rintro S T m n ⟨c,h,p⟩ ⟨d,g,q⟩
    refine ⟨fun i => c i + d i,?_,fun i => (covers_additive (M i) D).add (p i) (q i)⟩
    rw [sum_add_distrib, Nat.mul_add]
    exact Nat.add_le_add h g

theorem Avg.choose [Nonempty ι] (h : Avg M D R n) : ∃ i, Covers (M i) D R n := by
  obtain ⟨c,hc,all⟩ := h
  obtain ⟨i,_,hi⟩ := choose_small (univ_nonempty (α := ι)) (a := c) (n := n)
    (by simpa using hc)
  exact ⟨i,(covers_additive _ _).raise (all i) hi⟩

theorem avg_mix {χ : Type} [Fintype χ] {N : χ × ι → Finset (List α)} {c : χ → ℕ}
    (h : ∀ x, Avg (fun i => N (x,i)) D R (c x))
    (hc : (∑ x, c x) ≤ Fintype.card χ * n) : Avg N D R n := by
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice h
  refine ⟨fun t => b t.1 t.2,?_, fun t => (hb t.1).2 t.2⟩
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  calc
    _ ≤ ∑ x, Fintype.card ι * c x :=
        sum_mono (fun x _ => (hb x).1)
    _ = Fintype.card ι * (∑ x, c x) := (mul_sum _ _ _).symm
    _ ≤ Fintype.card ι * (Fintype.card χ * n) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem avg_leaf (valid : ∀ i, Valid U L (M i)) (hd : D ⊆ U)
    {s : Finset α} (ha : (s ∩ D).card ≤ a) : Avg M D {s} a := by
  refine ⟨fun _ => a,by simp,fun i => ?_⟩
  obtain ⟨p,hp⟩ := (valid i).1
  have ord := ((valid i).2.2 _ hp).trim (Subset.trans (inter_subset_right (s₁ := s)) hd)
  refine ⟨nodes (p.filter (· ∈ s ∩ D)),?_,?_⟩
  · rwa [nodes_card,ord.len]
  · intro r hr
    rw [mem_singleton.mp hr]
    exact ⟨p,hp,Subset.refl _⟩

/-- Emit the complement of K in a fixed order and follow a suffix order
    inside K. The label order is defined on the entire universe. -/
noncomputable def front (U K : Finset α) (p : List α) :=
  (U \ K).toList ++ p.filter (· ∈ K)

theorem front_valid {K : Finset α} {p : List α} (h : Orders U p) (hk : K ⊆ U) :
    Orders U (front U K p) := by
  have j := (orderList (U \ K)).join (h.trim hk) sdiff_disjoint
  rwa [sdiff_union_of_subset hk] at j

theorem avg_front {K C : Finset α} {N : ι → Finset (List α)}
    (inc : ∀ i p, p ∈ M i → front U K p ∈ N i)
    (common : ∀ s ∈ R, ∀ x ∈ D, x ∉ K → (x ∈ s ↔ x ∈ C))
    (clen : (C ∩ D).card ≤ a) (h : Avg M (D ∩ K) R n) :
    Avg N D R (a+n) := by
  obtain ⟨c,tot,all⟩ := h
  refine ⟨fun i => a+c i,?_,fun i => ?_⟩
  · rw [sum_add_distrib,sc,card_univ,Nat.mul_add]
    exact Nat.add_le_add_left tot _
  obtain ⟨P,cap,ok⟩ := all i
  let w := (U \ K).toList.filter (· ∈ C ∩ D)
  have wl : w.length ≤ a := by
    have hw : w.Nodup := (nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup hw]
    refine (card_le_card ?_).trans clen
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  refine ⟨nodes w ∪ P.image (w ++ ·),(card_union_le _ _).trans
    (Nat.add_le_add (by rwa [nodes_card]) (card_image_le.trans cap)),?_⟩
  intro s hs
  obtain ⟨p,hp,sub⟩ := ok s hs
  refine ⟨front U K p,inc _ _ hp,?_⟩
  have e : (front U K p).filter (· ∈ s ∩ D) = w ++ p.filter (· ∈ s ∩ (D ∩ K)) := by
    unfold front w
    rw [List.filter_append, List.filter_filter]
    congr 1
    · apply List.filter_congr
      intro x hx
      have hk := (mem_sdiff.mp (mem_toList.mp hx)).2
      by_cases hd : x ∈ D
      · simp [hd,common _ hs x hd hk]
      · simp [hd]
    · apply List.filter_congr
      intro x _
      simp [Bool.and_assoc]
  rw [e]
  exact Subset.trans nodes_append (union_subset_union (Subset.refl _) (image_mono _ sub))

end OrderMenus

/- Colors -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {U : Finset α} {q : ℕ}

/-- A seed colors the whole universe once. -/
abbrev Colorings (U : Finset α) (q : ℕ) := ↥U → Fin q

def paint [NeZero q] (f : Colorings U q) (x : α) : Fin q :=
  if h : x ∈ U then f ⟨x,h⟩ else 0

def keep [NeZero q] (f : Colorings U q) (S : Finset (Fin q)) : Finset α :=
  U.filter fun x => paint f x ∈ S

def closing [NeZero q] (V : Finset α) (f : Colorings U q) : Finset α :=
  keep f (V.image (paint f))

/-- Each collision can be recolored at x in q distinguishable ways.
    Its old color can be read back at y. -/
theorem collisions [NeZero q] {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    q * (univ.filter (fun f : Colorings U q => paint f x = paint f y)).card ≤
      Fintype.card (Colorings U q) := by
  let X : ↥U := ⟨x,hx⟩
  let Y : ↥U := ⟨y,hy⟩
  have yx : Y ≠ X := fun h => ne (congrArg Subtype.val h.symm)
  let E := univ.filter (fun f : Colorings U q => paint f x = paint f y)
  let upd := fun t : Fin q × Colorings U q => Function.update t.2 X t.1
  have inj : Set.InjOn upd ↑((univ : Finset (Fin q)) ×ˢ E) := by
    rintro ⟨i,f⟩ hf ⟨j,g⟩ hg e
    have ef : f X = f Y := by
      simpa only [paint,dif_pos hx,dif_pos hy,X,Y] using (mem_filter.mp (mem_product.mp hf).2).2
    have eg : g X = g Y := by
      simpa only [paint,dif_pos hx,dif_pos hy,X,Y] using (mem_filter.mp (mem_product.mp hg).2).2
    change Function.update f X i = Function.update g X j at e
    have ij : i=j := by simpa using congrFun e X
    have rest : ∀ z, z ≠ X → f z = g z :=
      fun z h => by simpa only [Function.update_of_ne h] using congrFun e z
    have fg : f=g := by
      funext z
      by_cases h : z=X
      · rw [h,ef,eg,rest Y yx]
      · exact rest z h
    rw [ij,fg]
  have h := card_le_card_of_injOn (t := univ) upd (fun _ _ => mem_univ _) inj
  rwa [card_product,card_univ,Fintype.card_fin,card_univ] at h

theorem one_retained [NeZero q] {x : α} {V : Finset α}
    (hx : x ∈ U) (xv : x ∉ V) (vu : V ⊆ U) :
    q * (univ.filter (fun f : Colorings U q => x ∈ closing V f)).card ≤
      V.card * Fintype.card (Colorings U q) := by
  let E := fun y => univ.filter (fun f : Colorings U q => paint f x = paint f y)
  have inc : (univ.filter (fun f : Colorings U q => x ∈ closing V f)) ⊆ V.biUnion E := by
    intro f hf
    obtain ⟨y,hy,e⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hf).2).2
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
  have sub : (V.biUnion E).card ≤ ∑ y ∈ V, (E y).card := card_biUnion_le
  refine (Nat.mul_le_mul_left q ((card_le_card inc).trans sub)).trans ?_
  rw [mul_sum]
  exact bound_sum fun y hy => collisions hx (vu hy) (fun xy => xv (xy ▸ hy))

theorem retained [NeZero q] {C V : Finset α}
    (cu : C ⊆ U) (vu : V ⊆ U) (dis : Disjoint C V) :
    q * (∑ f : Colorings U q, (C ∩ closing V f).card) ≤
      C.card * (V.card * Fintype.card (Colorings U q)) := by
  have form : ∀ f : Colorings U q, (C ∩ closing V f).card =
      ∑ x ∈ C, if x ∈ closing V f then (1 : ℕ) else 0 := by
    intro f
    rw [← filter_mem_eq_inter,card_filter]
  simp_rw [form]
  rw [sum_comm,mul_sum]
  apply bound_sum
  intro x hx
  rw [← card_filter]
  exact one_retained (cu hx) (fun hy => disjoint_left.mp dis hx hy) vu

/-- For every color subset, prepend the corresponding block to every
    continuation. No choice here depends on a particular request. -/
noncomputable def expandMenu [NeZero q] (f : Colorings U q) (M : Finset (List α)) :=
  (univ : Finset (Finset (Fin q))).biUnion fun S => M.image (front U (keep f S))

theorem expand_mem [NeZero q] (f : Colorings U q) (S : Finset (Fin q))
    {M : Finset (List α)} {p : List α} (hp : p ∈ M) :
    front U (keep f S) p ∈ expandMenu f M :=
  mem_biUnion.mpr ⟨S,mem_univ _,mem_image_of_mem _ hp⟩

theorem expand_valid [NeZero q] (f : Colorings U q)
    {M : Finset (List α)} {L : ℕ} (hm : Valid U L M) :
    Valid U (2^q * L) (expandMenu f M) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := hm.1
    exact ⟨_,expand_mem f ∅ hp⟩
  · unfold expandMenu
    have h : (univ : Finset (Finset (Fin q))).card = 2^q := by simp
    rw [← h]
    exact size_union (fun _ _ => card_image_le.trans hm.2.1)
  · intro p hp
    obtain ⟨S,_,mem⟩ := mem_biUnion.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
    exact front_valid (hm.2.2 _ hv) (filter_subset _ _)

end OrderMenus

/- Upper -/
set_option autoImplicit false
namespace OrderMenus
open Finset

variable {α : Type} [DecidableEq α] {ι : Type} [Fintype ι]
  {U D C : Finset α} {k r a h w : ℕ} {M : ι → Finset (List α)}
  {R : Finset (Finset α)}

/-- The seeds and their menus depend on U and the budget, before we see
    any of the subproblems to which this guarantee will be applied. -/
def Small (M : ι → Finset (List α)) (U : Finset α) (k r : ℕ) : Prop :=
  ∀ (R : Finset (Finset α)) (w : ℕ) (D : Finset α) (a : ℕ), Tree k R w → w ≤ r →
    D ⊆ U → (∀ s ∈ R, (s ∩ D).card ≤ a) → Avg M D R (2*a + 16*w)

theorem unrestricted_weight (sm : Small M U k r) (T : Tree k R w)
    (du : D ⊆ U) (len : ∀ s ∈ R, (s ∩ D).card ≤ a) :
    Avg M D R ((1+2*w/(r+1))*(2*a)+16*w) := by
  apply cut (avg_additive _ _) T
  exact fun S v sub t b => sm S v D a t b du (fun s hs => len s (sub hs))

private theorem short_child (sm : Small M U k (r/2)) (T : Tree k R w) (wr : w ≤ r)
    (du : D ⊆ U) (len : ∀ s ∈ R, (s ∩ D).card ≤ a) :
    Avg M D R (8*a+16*w) := by
  refine (avg_additive _ _).raise (unrestricted_weight sm T du len) ?_
  have hd : 2*w/(r/2+1) < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have := Nat.mul_le_mul_right (2*a) (show 1 + 2*w/(r/2+1) ≤ 4 by omega)
  omega

private theorem fork_sizes (T : Tree k R w) (wr : w ≤ r) (large : k ≤ C.card+h)
    (core : ∀ s ∈ R, C ⊆ s) (len : ∀ s ∈ R, (s ∩ D).card ≤ a) (hw : h ≤ w) :
    (C ∩ D).card ≤ a ∧ ((R.biUnion id ∩ D) \ C).card ≤ 2*r := by
  obtain ⟨⟨s,hs⟩,_,total⟩ := T.facts
  have sub : C ⊆ R.biUnion id := fun _ hx => mem_biUnion.mpr ⟨s,hs,core s hs hx⟩
  have vh : (R.biUnion id ∩ D) \ C ⊆ R.biUnion id \ C := by
    intro x hx
    obtain ⟨t,e⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp t).1,e⟩
  refine ⟨(card_le_card (inter_subset_inter (core s hs) (Subset.refl D))).trans (len s hs),
    (card_le_card vh).trans ?_⟩
  have := card_sdiff_add_card_eq_card sub
  omega

private theorem new_size {K s : Finset α} (sk : s.card=k) (cs : C ⊆ s) (large : k ≤ C.card+h) :
    (s ∩ (D ∩ K)).card ≤ h + ((C ∩ D) ∩ K).card := by
  have sub : s ∩ (D ∩ K) ⊆ (s \ C) ∪ ((C ∩ D) ∩ K) := by
    intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
    tauto
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  have := card_sdiff_add_card_eq_card cs
  omega

private theorem front_budget [NeZero (32*r)] {V : Finset α}
    (du : D ⊆ U) (ca : (C ∩ D).card ≤ a) (vu : V ⊆ U) (vr : V.card ≤ 2*r)
    (dis : Disjoint (C ∩ D) V) :
    (∑ f : Colorings U (32*r), (a + 16*w + 16*((C ∩ D) ∩ closing V f).card))
      ≤ Fintype.card (Colorings U (32*r)) * (2*a + 16*w) := by
  let n := Fintype.card (Colorings U (32*r))
  have nz : 32*r ≠ 0 := NeZero.ne _
  have col := retained (q := 32*r) (Subset.trans inter_subset_right du) vu dis
  have h : 16 * (∑ f : Colorings U (32*r), ((C ∩ D) ∩ closing V f).card) ≤ n * a := by
    apply Nat.le_of_mul_le_mul_left (c := 2*r) _ (by omega)
    calc
      _ = 32*r * (∑ f : Colorings U (32*r), ((C ∩ D) ∩ closing V f).card) := by ring
      _ ≤ _ := col
      _ ≤ a * (2*r*n) := Nat.mul_le_mul ca (Nat.mul_le_mul_right n vr)
      _ = _ := by ring
  rw [sum_add_distrib,sc,card_univ,← mul_sum]
  change n * (a + 16*w) + _ ≤ n * (2*a + 16*w)
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

theorem fork_step [NeZero (32*r)] (sm : Small M U k (r/2))
    {A B : Finset (Finset α)} {u v : ℕ}
    (ta : Tree k A u) (tb : Tree k B v) (pos : 0 < h)
    (large : k ≤ C.card+h) (core : ∀ s ∈ A∪B, C ⊆ s)
    (wr : u+v+h ≤ r) (du : D ⊆ U) (len : ∀ s ∈ A∪B, (s ∩ D).card ≤ a) :
    Avg (fun t : Colorings U (32*r) × ι => expandMenu t.1 (M t.2)) D (A∪B)
      (2*a+16*(u+v+h)) := by
  let V := (((A∪B).biUnion id) ∩ D) \ C
  have T := Tree.fork ta tb C h pos large core
  obtain ⟨ca,vr⟩ := fork_sizes T wr large core len (by omega)
  have vu : V ⊆ U := Subset.trans sdiff_subset (Subset.trans inter_subset_right du)
  have dis : Disjoint (C ∩ D) V := by
    apply disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).1
  refine avg_mix ?_ (front_budget du ca vu vr dis)
  intro f
  let K := closing V f
  let d := ((C ∩ D) ∩ K).card
  have common : ∀ s ∈ A∪B, ∀ x ∈ D, x ∉ K → (x ∈ s ↔ x ∈ C) := by
    intro s hs x hx xn
    refine ⟨fun xs => ?_, fun xc => core s hs xc⟩
    by_contra xc
    have xv : x ∈ V := mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,hs,xs⟩,hx⟩,xc⟩
    exact xn (mem_filter.mpr ⟨du hx,mem_image_of_mem _ xv⟩)
  have tail : ∀ s ∈ A∪B, (s ∩ (D ∩ K)).card ≤ h+d :=
    fun s hs => new_size (T.facts.2.1 s hs) (core s hs) large
  have sub : D ∩ K ⊆ U := Subset.trans inter_subset_left du
  have l := short_child sm ta (by omega) sub (fun s hs => tail s (mem_union_left _ hs))
  have g := short_child sm tb (by omega) sub (fun s hs => tail s (mem_union_right _ hs))
  have suf := (avg_additive _ _).add l g
  refine (avg_additive _ _).raise (avg_front (M := M)
    (fun _ _ hp => expand_mem f (V.image (paint f)) hp) common ca suf) ?_
  change a + (8*(h+d)+16*u + (8*(h+d)+16*v)) ≤ a+16*(u+v+h) + 16*d
  omega

theorem common_menus (U : Finset α) (k r : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty ι ∧
      ∃ M : ι → Finset (List α), (∀ i, Valid U (2^(64*r)) (M i)) ∧ Small M U k r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · subst r
      let M := fun _ : Unit => ({U.toList} : Finset (List α))
      have val : ∀ i, Valid U (2^(64*0)) (M i) := by
        intro i
        exact ⟨⟨_,mem_singleton_self _⟩,by simp [M],
          fun p hp => by rw [mem_singleton.mp hp]; exact orderList U⟩
      refine ⟨Unit,inferInstance,inferInstance,M,val,?_⟩
      intro R w D a T wr du len
      cases T with
      | leaf s hs =>
        exact (avg_additive _ _).raise (avg_leaf val du (len s (mem_singleton_self _))) (by omega)
      | fork _ _ _ _ pos _ _ => omega
    obtain ⟨J,fin,ne,N,val,sm⟩ := ih (r/2) (by omega)
    let : NeZero (32*r) := ⟨by omega⟩
    let : Nonempty J := ne
    let T := fun t : Colorings U (32*r) × J => expandMenu t.1 (N t.2)
    have ok : ∀ i, Valid U (2^(64*r)) (T i) := by
      intro i
      obtain ⟨a,b,c⟩ := expand_valid i.1 (val i.2)
      rw [← pow_add] at b
      exact ⟨a,b.trans (Nat.pow_le_pow_right (by omega) (by omega)),c⟩
    refine ⟨Colorings U (32*r) × J,inferInstance,inferInstance,T,ok,?_⟩
    intro R w D a tree wr du len
    cases tree with
    | leaf s hs =>
      exact (avg_additive _ _).raise (avg_leaf ok du (len s (mem_singleton_self _))) (by omega)
    | fork ta tb C h pos large core =>
      exact fork_step sm ta tb pos large core wr du len

theorem round_layout (r : ℕ) {f : Layout α} (hb : Batch U k R) (hf : Free R f) :
    ∃ g, FromMenu U (2^(64*r)) R g ∧
      cost R g ≤ (1+2*(cost R f-k)/(r+1))*(2*k)+16*(cost R f-k) := by
  obtain ⟨w,tree,hw⟩ := tree_of_layout hb hf
  obtain ⟨J,fin,ne,N,val,sm⟩ := common_menus U k r
  let : Nonempty J := ne
  have h := unrestricted_weight sm tree (Subset.refl U) (a := k) (by
    intro s hs
    rw [inter_eq_left.mpr (hb.2 _ hs).1,(hb.2 _ hs).2])
  obtain ⟨i,ok⟩ := h.choose
  obtain ⟨g,hg,c⟩ := ok.extract hb (val i)
  refine ⟨g,hg,c.trans ?_⟩
  have e : w ≤ cost R f - k := by omega
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ e)) _)) (Nat.mul_le_mul_left _ e)

private theorem rounding_arithmetic {b k F G : ℕ} (fk : k ≤ F)
    (bound : G ≤ (1+2*(F-k)/(b/64+1))*(2*k)+16*(F-k)) :
    (b+1)*G ≤ 256 * (k+b+1)*F := by
  let z := 2*(F-k)/(b/64+1)
  have prod : (b+1)*z ≤ 128*F := by
    calc
      _ ≤ 64*(b/64+1)*z := Nat.mul_le_mul_right _ (by omega)
      _ = 64*((b/64+1)*z) := Nat.mul_assoc _ _ _
      _ ≤ 64*(2*(F-k)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ _ := by omega
  calc
    _ ≤ (b+1)*((1+z)*(2*k)+16*(F-k)) := Nat.mul_le_mul_left _ bound
    _ = (b+1)*(2*k+16*(F-k)) + 2*((b+1)*z)*k := by ring
    _ ≤ (b+1)*(256*F) + 2*(128*F)*k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ prod))
    _ = _ := by ring

theorem upper {L b : ℕ} (lo : 2^b ≤ L) (k : ℕ) : Upper 256 k L b := by
  intro β inst U R hb f hf
  obtain ⟨g,⟨N,size,ord,rep⟩,h⟩ := round_layout (b/64) hb hf
  have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le b 64)
  exact ⟨g,⟨N,size.trans (lim.trans lo),ord,rep⟩,rounding_arithmetic (cost_ge hb hf) h⟩

end OrderMenus

/- Thin -/
set_option autoImplicit false
namespace OrderMenus
open Finset

variable {ι α : Type} [DecidableEq α] {pool : Finset α} {A : Finset ι}
  {L d t s : ℕ}

theorem term_le {i : ι} (hi : i ∈ A) (f : ι → ℕ) : f i ≤ ∑ j ∈ A, f j := by
  classical
  rw [← add_sum_erase A f hi]
  omega

private theorem half_step (B : ι → Finset α) (w : ι → ℕ)
    (non : pool.Nonempty) (p : 2*d ≤ pool.card) (sm : ∀ i ∈ A, (B i).card ≤ d) :
    ∃ x ∈ pool, 2 * (∑ i ∈ A with x ∈ B i, w i) ≤ ∑ i ∈ A, w i := by
  apply choose_small non
  simp_rw [sum_filter, ← mul_sum]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_mono
  intro i hi
  have sub : (pool.filter (· ∈ B i)) ⊆ B i := fun _ h => (mem_filter.mp h).2
  rw [← sum_filter, sc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := (card_le_card sub).trans (sm i hi); omega)

/-- A different label can be chosen at every step to halve the
    total weight of sets that contain all choices made so far. -/
theorem thin (B : ι → Finset α) (w : ι → ℕ)
    (p : 2*d+t ≤ pool.card) (sm : ∀ i ∈ A, (B i).card ≤ d) :
    ∃ S : Finset α, S ⊆ pool ∧ S.card = t ∧
      2^t * (∑ i ∈ A with S ⊆ B i, w i) ≤ ∑ i ∈ A, w i := by
  induction t generalizing A pool with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨x,hx,h⟩ := half_step B w (d := d) (pool := pool) (card_pos.mp (by omega))
      (by omega) sm
    obtain ⟨S,sub,n,g⟩ := ih (pool := pool.erase x) (A := A.filter (fun i => x ∈ B i))
      (by rw [card_erase_of_mem hx]; omega) (fun i hi => sm i (mem_filter.mp hi).1)
    have out : x ∉ S := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert x S,insert_subset hx (Subset.trans sub (erase_subset _ _)),
      by rw [card_insert_of_notMem out,n],?_⟩
    have eq : A.filter (fun i => insert x S ⊆ B i) =
        (A.filter (fun i => x ∈ B i)).filter (fun i => S ⊆ B i) := by
      ext i
      simp [insert_subset_iff, and_assoc]
    rw [eq, pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 g).trans h

abbrev Test (α : Type) (L : ℕ) := Fin L → Finset α

def tests (P : Finset α) (L d : ℕ) : Finset (Test α L) :=
  Fintype.piFinset (fun _ => P.powerset.filter (fun S => S.card ≤ d))

omit [DecidableEq α] in
theorem mem_tests {P : Finset α} {B : Test α L} :
    B ∈ tests P L d ↔ ∀ i, B i ⊆ P ∧ (B i).card ≤ d := by
  simp only [tests,Fintype.mem_piFinset,mem_filter,mem_powerset]

omit [DecidableEq α] in
theorem tests_card (P : Finset α) (L d : ℕ) : (tests P L d).card ≤ 2^(P.card*L) := by
  unfold tests
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left ((card_filter_le _ _).trans_eq (card_powerset _)) _

def hit (S : Finset α) (B : Test α L) : Prop := ∃ i, S ⊆ B i

instance (S : Finset α) (B : Test α L) : Decidable (hit S B) := by
  unfold hit
  infer_instance

/-- The next petal is chosen against every tuple of suffix sets at once. -/
theorem next_petal {P : Finset α} (mass : Test α L → ℕ)
    (p : 2*d+t ≤ pool.card) (slack : 2^s * L ≤ 2^t) :
    ∃ S : Finset α, S ⊆ pool ∧ S.card = t ∧
      2^s * (∑ B ∈ tests P L d with hit S B, mass B) ≤ ∑ B ∈ tests P L d, mass B := by
  let F := tests P L d
  let A := F ×ˢ (univ : Finset (Fin L))
  obtain ⟨S,sub,n,bound⟩ := thin (A := A) (fun i => i.1 i.2) (fun i => mass i.1)
    p (fun i hi => (mem_tests.mp (mem_product.mp hi).1 i.2).2)
  let f := fun (B : Test α L) (j : Fin L) => if S ⊆ B j then mass B else 0
  have b : 2^t * (∑ B ∈ F, ∑ j, f B j) ≤ (∑ B ∈ F, mass B)*L := by
    unfold A at bound
    rw [sum_filter,sum_product,sum_product] at bound
    simp only [sc,card_univ,Fintype.card_fin,← mul_sum] at bound
    rw [Nat.mul_comm _ L]
    exact bound
  let c := ∑ B ∈ F with hit S B, mass B
  have le : c ≤ ∑ B ∈ F, ∑ j, f B j := by
    unfold c
    rw [sum_filter]
    apply sum_mono
    intro B _
    by_cases hb : hit S B
    · rw [if_pos hb]
      obtain ⟨j,hj⟩ := hb
      have h := term_le (mem_univ j) (f B)
      exact le_trans (le_of_eq (by simp [f,hj] : mass B = f B j)) h
    · rw [if_neg hb]
      exact Nat.zero_le _
  refine ⟨S,sub,n,?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 2^t) _ (Nat.pow_pos (by decide))
  calc
    2^t * (2^s * c) = 2^s * (2^t * c) := by ring
    _ ≤ 2^s * ((∑ B ∈ F, mass B)*L) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ le).trans b)
    _ = (2^s * L) * (∑ B ∈ F, mass B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ slack

end OrderMenus

/- Pack -/
set_option autoImplicit false
namespace OrderMenus
open Finset
abbrev Row (G m : ℕ) := Fin G × Fin m
variable {α : Type} [DecidableEq α] {P : Finset α} {G m t L d s : ℕ}

def Packed (P : Finset α) (t : ℕ) (I : Finset (Row G m)) (p : Row G m → Finset α) : Prop :=
  (∀ i ∈ I, p i ⊆ P ∧ (p i).card = t) ∧
  ∀ i ∈ I, ∀ j ∈ I, i.1 = j.1 → i ≠ j → Disjoint (p i) (p j)

def score (I : Finset (Row G m)) (p : Row G m → Finset α) (B : Test α L) :=
  (I.filter fun i => hit (p i) B).card

private theorem score_update {I : Finset (Row G m)} {i : Row G m} (hi : i ∉ I)
    (p : Row G m → Finset α) (S : Finset α) (B : Test α L) :
    score (insert i I) (Function.update p i S) B =
      score I p B + if hit S B then 1 else 0 := by
  have e : (I.filter fun j => hit (Function.update p i S j) B) =
      (I.filter fun j => hit (p j) B) := by
    apply filter_congr
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  unfold score
  rw [filter_insert,Function.update_self,e]
  by_cases h : hit S B
  · rw [if_pos h,if_pos h,card_insert_of_notMem (fun hh => hi (mem_filter.mp hh).1)]
  · rw [if_neg h,if_neg h,Nat.add_zero]

omit [DecidableEq α] in
private theorem pack_extend {I : Finset (Row G m)} {i : Row G m} {p : Row G m → Finset α}
    (hi : i ∉ I) (h : Packed P t I p) {S : Finset α} (ss : S ⊆ P) (sz : S.card=t)
    (fresh : ∀ j ∈ I, i.1 = j.1 → Disjoint S (p j)) :
    Packed P t (insert i I) (Function.update p i S) := by
  have old : ∀ j ∈ I, Function.update p i S j = p j :=
    fun j hj => Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj)) _ _
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]; exact ⟨ss,sz⟩
    · rw [old j hj]; exact h.1 j hj
  · intro j hj k hk same ne
    rcases mem_insert.mp hj with rfl|hj
    · rcases mem_insert.mp hk with e|hk
      · exact (ne e.symm).elim
      · rw [Function.update_self,old _ hk]
        exact fresh k hk same
    · rw [old _ hj]
      rcases mem_insert.mp hk with e|hk
      · rw [e,Function.update_self]
        exact (fresh j hj (by rw [← e, same])).symm
      · rw [old _ hk]; exact h.2 _ hj _ hk same ne

/-- At each insertion the potential (sum over all tests) at most doubles.
    The set of tests is fixed before the first insertion. -/
theorem pack (I : Finset (Row G m)) (capacity : 2*d+t+m*t ≤ P.card)
    (slack : 2^s * L ≤ 2^t) :
    ∃ p, Packed P t I p ∧
      (∑ B ∈ tests P L d, 2^(s * score I p B)) ≤ (2:ℕ)^(P.card*L+I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,by simp [Packed],?_⟩
    simpa [score] using tests_card P L d
  | @insert i I hi ih =>
    obtain ⟨p,hp,cap⟩ := ih
    let J := I.filter (fun j => i.1 = j.1)
    have jn : J.card ≤ m := by
      have inj : Set.InjOn Prod.snd (↑J : Set (Row G m)) := by
        intro x hx y hy e
        exact Prod.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) e
      have h := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) inj
      rwa [card_univ,Fintype.card_fin] at h
    have used : (J.biUnion p).card ≤ m*t :=
      (size_union (f := p) (S := J) (n := t) (fun _ h =>
        (hp.1 _ (mem_filter.mp h).1).2.le)).trans (Nat.mul_le_mul_right _ jn)
    have sub : J.biUnion p ⊆ P := biUnion_subset.mpr
      (fun _ h => (hp.1 _ (mem_filter.mp h).1).1)
    have room : 2*d+t ≤ (P \ J.biUnion p).card := by
      have := card_sdiff_add_card_eq_card sub
      omega
    let mass := fun B : Test α L => (2:ℕ)^(s * score I p B)
    obtain ⟨S,ss,sz,chosen⟩ := next_petal (P := P) mass room slack
    have nice : ∀ j ∈ I, i.1 = j.1 → Disjoint S (p j) := by
      intro j hj same
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (ss hx)).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,same⟩,hy⟩)
    let p' := Function.update p i S
    refine ⟨p',pack_extend hi hp (Subset.trans ss sdiff_subset) sz nice,?_⟩
    have one : ∀ B : Test α L, 2^(s * score (insert i I) p' B) ≤
        mass B + 2^s * (if hit S B then mass B else 0) := by
      intro B
      unfold p' mass
      rw [score_update hi p S B]
      by_cases hb : hit S B
      · rw [if_pos hb, if_pos hb, Nat.mul_add, Nat.mul_one, pow_add,
          Nat.mul_comm _ (2^s)]
        exact Nat.le_add_left _ _
      · simp [hb]
    refine (sum_mono (fun B _ => one B)).trans ?_
    rw [sum_add_distrib,← mul_sum,← sum_filter,card_insert_of_notMem hi,
      ← Nat.add_assoc,pow_succ,Nat.mul_two]
    exact Nat.add_le_add cap (chosen.trans cap)

theorem few_hits {B : ℕ} (pos : 0 < B) (limit : L ≤ 2^B) (enough : 4*B ≤ t)
    (hm : 1 ≤ m) (hc : P.card = 8*(m*t)) :
    ∃ p : Row (64*L) m → Finset α, Packed P t univ p ∧
      ∀ F ∈ tests P L (2*(m*t)), 2 * score univ p F ≤ 64*L*m := by
  let s := t-B
  have eq : s+B=t := by omega
  have slack : 2^s * L ≤ 2^t := by
    calc
      _ ≤ 2^s * 2^B := Nat.mul_le_mul_left _ limit
      _ = 2^t := by rw [← pow_add,eq]
  have mt := Nat.mul_le_mul_right t hm
  have capacity : 2*(2*(m*t))+t+m*t ≤ P.card := by omega
  obtain ⟨p,hp,bound⟩ := pack (P := P) (univ : Finset (Row (64*L) m)) capacity slack
  refine ⟨p,hp,?_⟩
  intro F hf
  have h := (term_le hf _).trans bound
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  simp only [card_univ,Row,Fintype.card_prod,Fintype.card_fin,hc] at e
  have bal : 2 * (8*(m*t)*L + 64*L*m) ≤ s*(64*L*m) := by
    have h1 := Nat.mul_le_mul_right (L*m) (show 16*t+128 ≤ s*64 by omega)
    convert h1 using 1 <;> ring
  apply Nat.le_of_mul_le_mul_left (c := s) _ (by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 2 e).trans bal

end OrderMenus

/- Suffix -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {P U S : Finset α} {L z : ℕ}

omit [DecidableEq α] in
theorem lift_prefix {p w : List α} {f : α → Bool}
    (hp : p <+: w.filter f) : ∃ q, q <+: w ∧ q.filter f = p := by
  induction w generalizing p with
  | nil =>
    have h := hp.length_le
    simp at h
    exact ⟨[],by simp,by simp [h]⟩
  | cons a w ih =>
    by_cases ha : f a = true
    · cases p with
      | nil => exact ⟨[],by simp,by simp⟩
      | cons b p =>
        rw [List.filter_cons_of_pos ha, List.cons_prefix_cons] at hp
        obtain ⟨q,hq,eq⟩ := ih hp.2
        exact ⟨a::q,(List.prefix_cons_inj _).mpr hq,by rw [List.filter_cons_of_pos ha,eq,hp.1]⟩
    · rw [List.filter_cons_of_neg ha] at hp
      obtain ⟨q,hq,eq⟩ := ih hp
      exact ⟨a::q,(List.prefix_cons_inj _).mpr hq,by rw [List.filter_cons_of_neg ha,eq]⟩

def late (P : Finset α) (z : ℕ) (w : List α) :=
  P \ ((w.filter (· ∈ P)).take (6*z)).toFinset

theorem late_size {w : List α} (pu : P ⊆ U) (pc : P.card = 8*z) (ord : Orders U w) :
    (late P z w).card = 2*z := by
  have h := ord.trim pu
  have le : 6*z ≤ (w.filter (· ∈ P)).length := by rw [h.len]; omega
  let v := (w.filter (· ∈ P)).take (6*z)
  have sub : v.toFinset ⊆ P := by
    intro x hx
    exact (h.mem _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have b := card_sdiff_add_card_eq_card sub
  have e : v.toFinset.card = 6*z :=
    (List.toFinset_card_of_nodup (show v.Nodup from h.1.take)).trans (List.length_take_of_le le)
  change (P \ v.toFinset).card = 2*z
  omega

/-- If a petal is missing from the global public suffix, its early element
    already appears in every request prefix with at least 6z public labels. -/
theorem early {p w : List α} {T : Finset α}
    (ts : T ⊆ S) (tp : T ⊆ P)
    (no : ¬ T ⊆ late P z w) (hp : p <+: w.filter (· ∈ S))
    (deep : 6*z ≤ (p.toFinset ∩ P).card) : ∃ x ∈ T, x ∈ p := by
  obtain ⟨q,qw,qp⟩ := lift_prefix hp
  let r := q.filter (· ∈ P)
  have sub : p.toFinset ∩ P ⊆ r.toFinset := by
    intro x hx
    obtain ⟨xp,xp'⟩ := mem_inter.mp hx
    rw [← qp,List.mem_toFinset] at xp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(List.mem_filter.mp xp).1,decide_eq_true xp'⟩)
  have len := deep.trans ((card_le_card sub).trans r.toFinset_card_le)
  have pref : r <+: w.filter (· ∈ P) := qw.filter _
  have e : (w.filter (· ∈ P)).take (6*z) = r.take (6*z) := by
    have eq := congrArg (List.take (6*z)) (List.prefix_iff_eq_take.mp pref)
    rwa [List.take_take,Nat.min_eq_left len,eq_comm] at eq
  by_contra! miss
  apply no
  intro x hx
  refine mem_sdiff.mpr ⟨tp hx,fun h => miss x hx ?_⟩
  rw [e,List.mem_toFinset] at h
  rw [← qp]
  exact List.mem_filter.mpr
    ⟨(List.mem_filter.mp (List.mem_of_mem_take h)).1,decide_eq_true (ts hx)⟩

theorem test_for_menu {M : Finset (List α)}
    (pu : P ⊆ U) (pc : P.card = 8*z)
    (size : M.card ≤ L) (all : ∀ p ∈ M, Orders U p) :
    ∃ F ∈ tests P L (2*z), ∀ p ∈ M, ∃ j, F j = late P z p := by
  classical
  have card : Fintype.card ↥M ≤ L := by rwa [Fintype.card_coe]
  let idx := fun x : ↥M => Fin.castLE card (Fintype.equivFin ↥M x)
  have inj : Function.Injective idx := (Fin.castLE_injective card).comp (Fintype.equivFin ↥M).injective
  let suffix := fun p : ↥M => late P z p.val
  let F := Function.extend idx suffix (fun _ => ∅)
  have ep : ∀ p, F (idx p) = suffix p := inj.extend_apply _ _
  refine ⟨F,mem_tests.mpr ?_,fun p hp => ⟨idx ⟨p,hp⟩,ep _⟩⟩
  intro i
  by_cases hi : ∃ p, idx p = i
  · obtain ⟨p,rfl⟩ := hi
    rw [ep]
    exact ⟨sdiff_subset,(late_size pu pc (all p.val p.property)).le⟩
  · unfold F
    rw [Function.extend_apply' _ _ _ hi]
    simp

end OrderMenus

/- Hard -/
set_option autoImplicit false
namespace OrderMenus
open Finset

/-- A group is specified by a private tag set and disjoint petals.
    Public labels omitted by all petals form part of its core. -/
structure Hard (α : Type) [DecidableEq α] (G m k t : ℕ) where
  pub : Finset α
  tag : Fin G → Finset α
  petal : Row G m → Finset α
  pool : pub.card = 8*(m*t)
  sizes : ∀ i, (tag i).card + 7*(m*t) + t = k
  privateTag : ∀ i, Disjoint (tag i) pub
  separate : ∀ i j, i ≠ j → Disjoint (tag i) (tag j)
  packed : Packed pub t univ petal
  enough : 10*(m*t) ≤ k
  mpos : 0 < m
  tpos : 0 < t

namespace Hard
variable {α : Type} [DecidableEq α] {G m k t : ℕ} (H : Hard α G m k t)

def used (g : Fin G) := univ.biUnion fun j => H.petal (g,j)
def core (g : Fin G) := H.tag g ∪ (H.pub \ H.used g)
def req (i : Row G m) := H.core i.1 ∪ H.petal i
def fam := univ.image H.req
def labels := H.pub ∪ univ.biUnion H.tag

theorem psub (i : Row G m) : H.petal i ⊆ H.pub := (H.packed.1 i (mem_univ _)).1
theorem pcard (i : Row G m) : (H.petal i).card = t := (H.packed.1 i (mem_univ _)).2
theorem pused (i : Row G m) : H.petal i ⊆ H.used i.1 :=
  fun _ h => mem_biUnion.mpr ⟨i.2,mem_univ _,h⟩

theorem used_card (g : Fin G) : (H.used g).card = m*t := by
  unfold used
  rw [card_biUnion]
  · simp [H.pcard]
  · intro i _ j _ ne
    exact H.packed.2 (g,i) (mem_univ _) (g,j) (mem_univ _) rfl
      (fun e => ne (congrArg Prod.snd e))

theorem core_petal (i : Row G m) : Disjoint (H.core i.1) (H.petal i) := by
  rw [core,disjoint_union_left]
  exact ⟨Disjoint.mono_right (H.psub i) (H.privateTag i.1),
    Disjoint.mono_right (H.pused i) sdiff_disjoint⟩

theorem core_card (g : Fin G) : (H.core g).card + t = k := by
  have sub : H.used g ⊆ H.pub := biUnion_subset.mpr fun _ _ => H.psub _
  have e := card_sdiff_add_card_eq_card sub
  rw [H.used_card,H.pool] at e
  rw [core,card_union_of_disjoint (Disjoint.mono_right sdiff_subset (H.privateTag g))]
  have := H.sizes g
  omega

theorem req_card (i : Row G m) : (H.req i).card = k := by
  rw [req,card_union_of_disjoint (H.core_petal i),H.pcard,H.core_card]

theorem tag_or_public {i : Row G m} {x : α} (hx : x ∈ H.req i) :
    x ∈ H.tag i.1 ∨ x ∈ H.pub := by
  rcases mem_union.mp hx with hc|hp
  · exact (mem_union.mp hc).imp_right (fun h => (mem_sdiff.mp h).1)
  · exact Or.inr (H.psub i hp)

theorem member (i : Row G m) : H.req i ∈ H.fam := mem_image_of_mem _ (mem_univ i)

theorem identify {i j : Row G m} {W : Finset α}
    (wi : W ⊆ H.req i) (wj : W ⊆ H.req j) (deep : 8*(m*t) < W.card)
    (touch : ∃ x ∈ H.petal i, x ∈ W) : i = j := by
  obtain ⟨x,hx,xn⟩ := exists_mem_notMem_of_card_lt_card (H.pool.trans_lt deep)
  have same : i.1 = j.1 := by
    by_contra ne
    exact disjoint_left.mp (H.separate _ _ ne) ((H.tag_or_public (wi hx)).resolve_right xn)
      ((H.tag_or_public (wj hx)).resolve_right xn)
  obtain ⟨y,hy,yw⟩ := touch
  have yj := wj yw
  rw [req,← same] at yj
  have hyp := (mem_union.mp yj).resolve_left
    (fun h => disjoint_left.mp (H.core_petal i) h hy)
  by_contra ne
  exact disjoint_left.mp (H.packed.2 i (mem_univ _) j (mem_univ _) same ne) hy hyp

include H in
theorem mtpos : 0 < m*t := Nat.mul_pos H.mpos H.tpos

theorem injective : Function.Injective H.req := by
  intro i j eq
  have hp := card_pos.mp ((H.pcard i).symm ▸ H.tpos : 0 < (H.petal i).card)
  obtain ⟨x,hx⟩ := hp
  apply H.identify (W := H.req i) (Subset.refl _) (by rw [eq])
  · rw [H.req_card]
    have := H.enough
    have := H.mtpos
    omega
  · exact ⟨x,hx,mem_union_right _ hx⟩

theorem fam_card : H.fam.card = G*m := by
  rw [fam,card_image_of_injective _ H.injective]
  simp [Row]

theorem batch (hg : 0 < G) : Batch H.labels k H.fam := by
  refine ⟨card_pos.mp (by rw [H.fam_card];exact Nat.mul_pos hg H.mpos),?_⟩
  intro S h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  refine ⟨?_,H.req_card _⟩
  intro x hx
  rcases H.tag_or_public hx with xt|xp
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_univ _,xt⟩)
  · exact mem_union_left _ xp

theorem free_price : ∃ f, Free H.fam f ∧ cost H.fam f ≤ G*k + (G*m)*t := by
  classical
  let head := fun g => (H.core g).toList
  let tail := fun i => (H.petal i).toList
  let f := Function.extend H.req (fun i => head i.1 ++ tail i) (fun _ => [])
  have eq : ∀ i, f (H.req i) = head i.1 ++ tail i := H.injective.extend_apply _ _
  refine ⟨f,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    rw [eq]
    exact (orderList _).join (orderList _) (H.core_petal i)
  let A := univ.biUnion (fun g => nodes (head g))
  let B := univ.biUnion (fun i : Row G m => (nodes (tail i)).image (head i.1 ++ ·))
  have smallA : A.card ≤ G*k := by
    have h : A.card ≤ (univ : Finset (Fin G)).card*k := by
      apply size_union
      intro g _
      rw [nodes_card,show (head g).length = _ from (orderList _).len]
      have := H.core_card g
      omega
    simpa using h
  have smallB : B.card ≤ (G*m)*t := by
    have h : B.card ≤ (univ : Finset (Row G m)).card*t := by
      apply size_union
      intro i _
      refine card_image_le.trans ?_
      rw [nodes_card,show (tail i).length = _ from (orderList _).len,H.pcard]
    simpa [Row] using h
  refine (card_le_card ?_).trans ((card_union_le A B).trans (Nat.add_le_add smallA smallB))
  apply biUnion_subset.mpr
  intro s hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  rw [eq]
  apply Subset.trans nodes_append
  exact union_subset_union (fun _ h => mem_biUnion.mpr ⟨i.1,mem_univ _,h⟩)
    (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩)

end Hard
end OrderMenus

/- Charge -/
set_option autoImplicit false
namespace OrderMenus.Hard
open Finset
variable {α : Type} [DecidableEq α] {G m k t L : ℕ} (H : Hard α G m k t)

theorem deep_identifies {i j : Row G m} {w v : List α}
    (ord : Orders (H.req i) (w.filter (· ∈ H.req i)))
    (nod : ¬ H.petal i ⊆ late H.pub (m*t) w)
    (pref : v <+: w.filter (· ∈ H.req i))
    (sub : v.toFinset ⊆ H.req j)
    (deep : k-m*t < v.length) : i = j := by
  have card : v.toFinset.card = v.length :=
    List.toFinset_card_of_nodup (ord.1.sublist pref.sublist)
  have wi : v.toFinset ⊆ H.req i := by
    intro x hx
    exact (ord.mem x).mp (pref.subset (List.mem_toFinset.mp hx))
  have small : v.toFinset \ H.pub ⊆ H.tag i.1 := by
    intro x hx
    obtain ⟨h,e⟩ := mem_sdiff.mp hx
    exact (H.tag_or_public (wi h)).resolve_right e
  have big := H.enough
  have hs := card_le_card small
  have ht := H.sizes i.1
  have part := card_sdiff_add_card_inter v.toFinset H.pub
  have touch := early (S := H.req i) subset_union_right (H.psub i) nod pref (by omega)
  exact H.identify wi sub (by omega) (by simpa only [List.mem_toFinset] using touch)

/-- A charge to the single shared trie. Neither the order index nor
    the request identity is appended to a prefix. -/
theorem menu_price (hg : 0 < G)
    (small : ∀ F ∈ tests H.pub L (2*(m*t)), 2 * score univ H.petal F ≤ G*m)
    (g : Layout α) (mg : FromMenu H.labels L H.fam g) :
    (G*m)*(m*t) ≤ 2*cost H.fam g := by
  have gf := mg.free (H.batch hg)
  have go := fun i => gf _ (H.member i)
  have gl : ∀ i, (g (H.req i)).length = k := fun i => (go i).len.trans (H.req_card i)
  obtain ⟨M,sz,all,menu⟩ := mg
  obtain ⟨F,hf,rep⟩ := test_for_menu (U := H.labels) subset_union_left H.pool sz all
  let I := univ.filter (fun i => ¬ hit (H.petal i) F)
  have enough : G*m ≤ 2*I.card := by
    have hh := small F hf
    have e := card_filter_add_card_filter_not (s := univ) (fun i => hit (H.petal i) F)
    change _ + I.card = _ at e
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at e
    change score univ H.petal F + I.card = G*m at e
    omega
  let point := fun x : Row G m × ℕ => (g (H.req x.1)).take (k-m*t+x.2+1)
  let T := I ×ˢ range (m*t)
  have lim : ∀ x ∈ T, k-m*t+x.2+1 ≤ (g (H.req x.1)).length := by
    intro x hx
    have h := mem_range.mp (mem_product.mp hx).2
    have := H.enough
    rw [gl]
    omega
  have inc : Set.MapsTo point ↑T ↑(H.fam.biUnion (fun r => nodes (g r))) := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,H.member x.1,node_iff.mpr ⟨_,Nat.succ_pos _,lim x hx,rfl⟩⟩
  have inj : Set.InjOn point ↑T := by
    intro x hx y hy eq
    have lx : (point x).length = k-m*t+x.2+1 := List.length_take_of_le (lim x hx)
    have ly : (point y).length = k-m*t+y.2+1 := List.length_take_of_le (lim y hy)
    have same : (point x).length = (point y).length := congrArg List.length eq
    refine Prod.ext ?_ (by omega)
    obtain ⟨w,hw,repw⟩ := menu _ (H.member x.1)
    obtain ⟨a,ha⟩ := rep _ hw
    have miss := (mem_filter.mp (mem_product.mp hx).1).2
    have no : ¬ H.petal x.1 ⊆ late H.pub (m*t) w :=
      fun sub => miss ⟨a,by rwa [ha]⟩
    have pre : point x <+: w.filter (· ∈ H.req x.1) := by
      rw [← repw]; exact List.take_prefix _ _
    refine H.deep_identifies (v := point x) (by rw [← repw]; exact go x.1)
      no pre ?_ (by omega)
    intro z hz
    rw [eq,List.mem_toFinset] at hz
    exact ((go y.1).mem _).mp (List.mem_of_mem_take hz)
  have h : T.card ≤ cost H.fam g := card_le_card_of_injOn point inc inj
  unfold T at h
  rw [card_product,card_range] at h
  calc
    _ ≤ (2*I.card)*(m*t) := Nat.mul_le_mul_right _ enough
    _ = 2*(I.card*(m*t)) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 h

end OrderMenus.Hard

/- Lower -/
set_option autoImplicit false
namespace OrderMenus
open Finset

variable {k t B L m : ℕ}

private theorem prices {G F M : ℕ} (free : F ≤ G*k + G*m*t)
    (menu : G*m*(m*t) ≤ 2*M) (top : k ≤ 20*(m*t)) :
    m * F ≤ 42 * M := by
  calc
    m * F ≤ m * (G*(20*(m*t)) + G*m*t) :=
      Nat.mul_le_mul_left _ (free.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ top) _))
    _ = 21*(G*m*(m*t)) := by ring
    _ ≤ 21*(2*M) := Nat.mul_le_mul_left _ menu
    _ = _ := by ring

/-- The same packing works with a prescribed number of rows per group. -/
def Witness (k L m : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (U : Finset α) (R : Finset (Finset α)),
    Batch U k R ∧ R.card = 64*L*m ∧ ∃ f, Free R f ∧
      ∀ g, FromMenu U L R g → m * cost R f ≤ 42 * cost R g

theorem tagged (bl : 1 ≤ B) (hl : 1 ≤ L) (limit : L ≤ 2^B)
    (hm : 1 ≤ m) (tb : 4*B ≤ t) (bot : 10*(m*t) ≤ k) (top : k ≤ 20*(m*t)) :
    Witness k L m := by
  let z := m*t
  let d := k-7*z-t
  let G := 64*L
  let X := Fin (8*z) ⊕ (Fin G × Fin d)
  let P : Finset X := univ.image Sum.inl
  let tag := fun i : Fin G => (univ : Finset (Fin d)).image (fun j => (Sum.inr (i,j) : X))
  have pc : P.card = 8*(m*t) := by
    unfold P
    rw [card_image_of_injective _ Sum.inl_injective,card_fin]
  obtain ⟨p,pack,hits⟩ := few_hits bl limit tb hm pc
  have size : ∀ i, (tag i).card + 7*(m*t)+t = k := by
    intro i
    have inj : Function.Injective (fun j : Fin d => (Sum.inr (i,j) : X)) := by
      intro x y h
      exact congrArg Prod.snd (Sum.inr.inj h)
    unfold tag
    rw [card_image_of_injective _ inj,card_fin]
    have tz := Nat.le_mul_of_pos_left t hm
    unfold d z
    omega
  have priv : ∀ i, Disjoint (tag i) P := by
    intro i
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,e⟩ := mem_image.mp hy
    contradiction
  have sep : ∀ i j, i ≠ j → Disjoint (tag i) (tag j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,e⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst (Sum.inr.inj e.symm))
  let H : Hard X G m k t := ⟨P,tag,p,pc,size,priv,sep,pack,bot,hm,by omega⟩
  have gp : 0 < G := by unfold G; omega
  obtain ⟨f,hf,cap⟩ := H.free_price
  exact ⟨X,inferInstance,H.labels,H.fam,H.batch gp,H.fam_card,f,hf,
    fun g hg => prices cap (H.menu_price gp hits g hg) top⟩

theorem witness (bl : 1 ≤ B) (hl : 1 ≤ L) (limit : L ≤ 2^B)
    (hm : 1 ≤ m) (fit : m*(40*B) ≤ k) : Witness k L m := by
  let t := k/(10*m)
  have pos : 0 < 10*m := by omega
  have tb : 4*B ≤ t := (Nat.le_div_iff_mul_le pos).mpr
    (by convert fit using 1; ring)
  have bot : 10*(m*t) ≤ k := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have top : k ≤ 20*(m*t) := by
    have le := Nat.lt_mul_div_succ k pos
    have h : 10*m*(t+1) ≤ 10*m*(2*t) := Nat.mul_le_mul_left _ (by omega)
    exact (le.le.trans h).trans_eq (by ring)
  exact tagged bl hl limit hm tb bot top

theorem single (k L : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (U : Finset α) (R : Finset (Finset α)),
      Batch U k R ∧ R.card = 1 ∧ ∃ f, Free R f ∧ ∀ g, FromMenu U L R g → cost R f ≤ cost R g := by
  let U := range k
  have hb : Batch U k {U} := ⟨singleton_nonempty _,by simp [U]⟩
  have hf : Free {U} Finset.toList := fun _ _ => orderList _
  refine ⟨ℕ,inferInstance,U,{U},hb,card_singleton _,Finset.toList,hf,?_⟩
  intro g hg
  have price : cost {U} Finset.toList = k := by
    simp only [cost,singleton_biUnion,nodes_card,(orderList U).len,U,card_range]
  rw [price]
  exact cost_ge hb (hg.free hb)

theorem lower {b : ℕ} (hl : 1 ≤ L) (lim : L < 2^(b+1)) (k : ℕ) :
    Lower 4096 k L b := by
  let B := b+1
  let m := k/(40*B)
  have bp : 1 ≤ B := by unfold B; omega
  have lim' : L ≤ 2^B := lim.le
  have bp' : 0 < 40*B := by omega
  have klt : k < m*(40*B)+40*B := Nat.lt_div_mul_add bp'
  by_cases h : 1 ≤ m
  · have fit : m*(40*B) ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    obtain ⟨α,inst,U,R,hb,_,f,hf,all⟩ := witness bp hl lim' h fit
    refine ⟨α,inst,U,R,hb,f,hf,?_⟩
    intro g hg
    have bk : k+b+1 ≤ 81*B*m := by
      have e : m*(40*B) = 40*(B*m) := by ring
      have hbm : B ≤ B*m := Nat.le_mul_of_pos_right _ h
      have bb : B=b+1 := rfl
      rw [Nat.mul_assoc]
      omega
    calc
      _ ≤ 81*B*m*cost R f := Nat.mul_le_mul_right _ bk
      _ = 81*B*(m*cost R f) := by ring
      _ ≤ 81*B*(42*cost R g) := Nat.mul_le_mul_left _ (all g hg)
      _ = 3402*B*cost R g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (by decide : 3402 ≤ 4096))
  · obtain ⟨α,inst,U,R,hb,_,f,hf,all⟩ := single k L
    refine ⟨α,inst,U,R,hb,f,hf,?_⟩
    intro g hg
    have mz : m = 0 := Nat.eq_zero_of_not_pos h
    rw [mz,zero_mul] at klt
    have bb : B = b+1 := rfl
    exact Nat.mul_le_mul (by omega) (all g hg)

end OrderMenus

/- Main -/
set_option autoImplicit false
namespace OrderMenus

theorem tradeoff : Claim := by
  refine ⟨4096,by decide,?_⟩
  intro k L hk hl
  have lo := Nat.log2_self_le (show L ≠ 0 by omega)
  have hi : L < 2^(L.log2+1) := Nat.lt_log2_self
  refine ⟨L.log2,lo,hi,?_,lower hl hi k⟩
  intro β inst U R hb f hf
  obtain ⟨g,hg,bound⟩ := upper lo k U R hb f hf
  refine ⟨g,hg,bound.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 256 ≤ 4096))

end OrderMenus

/- Anchors -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {R : Finset (Finset α)} {f : Layout α} {d L k : ℕ}

def owners (R : Finset (Finset α)) (f : Layout α) (p : List α) :=
  R.filter (fun s => p <+: f s)

omit [DecidableEq α] in
theorem below {p q w : List α} (a : p <+: w) (b : q <+: w)
    (len : p.length ≤ q.length) : p <+: q := by
  apply List.prefix_iff_eq_take.mpr
  rw [List.prefix_iff_eq_take.mp b,List.take_take,Nat.min_eq_left len]
  exact List.prefix_iff_eq_take.mp a

/-- Repeatedly select a representative below a deepest heavy prefix. -/
theorem anchors (f : Layout α) (small : R.card < (L+1)*(d+1)) :
    ∃ A ⊆ R, A.card ≤ L ∧ ∀ p, d < (owners R f p).card → ∃ s ∈ A, p <+: f s := by
  induction L generalizing R with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    intro p hp
    have sub : (owners R f p).card ≤ R.card := card_filter_le _ _
    omega
  | succ L ih =>
    let V := (R.biUnion fun s => (f s).inits.toFinset).filter
      (fun p => d < (owners R f p).card)
    have mem : ∀ p, d < (owners R f p).card → p ∈ V := by
      intro p hp
      obtain ⟨s,hs⟩ := card_pos.mp (Nat.zero_lt_of_lt hp)
      obtain ⟨sr,ps⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨s,sr,List.mem_toFinset.mpr
        ((List.mem_inits _ _).mpr ps)⟩,hp⟩
    by_cases non : V.Nonempty
    · obtain ⟨q,hq,maxq⟩ := exists_max_image V List.length non
      let B := owners R f q
      have many : d < B.card := (mem_filter.mp hq).2
      obtain ⟨s,hs⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
      obtain ⟨sr,qs⟩ := mem_filter.mp hs
      have next : (R \ B).card < (L+1)*(d+1) := by
        have := card_sdiff_add_card_eq_card (show B ⊆ R from filter_subset _ _)
        rw [Nat.succ_mul] at small
        omega
      obtain ⟨A,sub,sz,ok⟩ := ih next
      refine ⟨insert s A,insert_subset sr (Subset.trans sub sdiff_subset),
        (card_insert_le _ _).trans (Nat.succ_le_succ sz),?_⟩
      intro p hp
      by_cases touch : ∃ t ∈ B, p <+: f t
      · obtain ⟨t,ht,pt⟩ := touch
        have pq := below pt (mem_filter.mp ht).2 (maxq p (mem p hp))
        exact ⟨s,mem_insert_self _ _,pq.trans qs⟩
      · have still : owners R f p ⊆ owners (R \ B) f p := by
          intro t ht
          obtain ⟨tr,pt⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨tr,fun tb => touch ⟨t,tb,pt⟩⟩,pt⟩
        obtain ⟨t,ht,pt⟩ := ok p (hp.trans_le (card_le_card still))
        exact ⟨t,mem_insert_of_mem ht,pt⟩
    · exact ⟨∅,empty_subset _,by simp,fun p hp => (non ⟨p,mem p hp⟩).elim⟩

theorem preserve {U : Finset α} (hb : Batch U k R) (hf : Free R f)
    (small : R.card < (L+1)*(d+1)) (active : d < R.card) :
    ∃ g, FromMenu U L R g ∧ ∀ p, d < (owners R f p).card →
      ∀ s ∈ R, p <+: f s → p <+: g s := by
  classical
  obtain ⟨A,sub,sz,ok⟩ := anchors f small
  let full := fun t => f t ++ (U \ t).toList
  have ord : ∀ t ∈ A, Orders U (full t) := by
    intro t ht
    have h := (hf t (sub ht)).join (orderList (U \ t)) sdiff_disjoint.symm
    rw [union_comm,sdiff_union_of_subset (hb.2 _ (sub ht)).1] at h
    exact h
  have select : ∀ s, ∃ t, s ∈ R → t ∈ A ∧
      ∀ p, d < (owners R f p).card → p <+: f s → p <+: f t := by
    intro s
    let V := (f s).inits.toFinset.filter (fun p => d < (owners R f p).card)
    have non : [] ∈ V := mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((List.mem_inits _ _).mpr List.nil_prefix),by simpa [owners] using active⟩
    obtain ⟨q,hq,maxq⟩ := exists_max_image V List.length ⟨_,non⟩
    obtain ⟨qs,heavy⟩ := mem_filter.mp hq
    obtain ⟨t,ht,qt⟩ := ok q heavy
    refine ⟨t,fun _ => ⟨ht,?_⟩⟩
    intro p hp ps
    have inn : p ∈ V := mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr ps),hp⟩
    exact (below ps ((List.mem_inits _ _).mp (List.mem_toFinset.mp qs)) (maxq p inn)).trans qt
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice select
  let g := fun s => (full (a s)).filter (· ∈ s)
  refine ⟨g,⟨A.image full,card_image_le.trans sz,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact ord t ht
  · exact fun s hs => ⟨_,mem_image_of_mem _ (ha s hs).1,rfl⟩
  · intro p hp s hs ps
    have pt := (ha s hs).2 p hp ps
    have pp : p <+: full (a s) := pt.trans (List.prefix_append _ _)
    have eq : p.filter (· ∈ s) = p := List.filter_eq_self.mpr
      (fun x hx => decide_eq_true (((hf s hs).mem x).mp (ps.subset hx)))
    have hit := pp.filter (fun x => decide (x ∈ s))
    rwa [eq] at hit

theorem preserve_cost {g : Layout α} (lens : ∀ s ∈ R, (f s).length = (g s).length)
    (kept : ∀ p, d < (owners R f p).card → ∀ s ∈ R, p <+: f s → p <+: g s) :
    cost R g ≤ max 1 d * cost R f := by
  let dest := fun p => (owners R f p).image (fun s => (g s).take p.length)
  have bound : ∀ p, (dest p).card ≤ max 1 d := by
    intro p
    by_cases h : d < (owners R f p).card
    · have sub : dest p ⊆ {p} := by
        intro v hv
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
        obtain ⟨sr,ps⟩ := mem_filter.mp hs
        exact mem_singleton.mpr (List.prefix_iff_eq_take.mp (kept p h s sr ps)).symm
      exact (card_le_card sub).trans (by simp)
    · exact card_image_le.trans ((Nat.le_of_not_lt h).trans (le_max_right _ _))
  let T := R.biUnion fun s => nodes (f s)
  have sub : R.biUnion (fun s => nodes (g s)) ⊆ T.biUnion dest := by
    intro v hv
    obtain ⟨s,hs,vs⟩ := mem_biUnion.mp hv
    obtain ⟨i,hi,lg,rfl⟩ := node_iff.mp vs
    rw [← lens s hs] at lg
    let p := (f s).take i
    have mem : p ∈ T := mem_biUnion.mpr ⟨s,hs,node_iff.mpr ⟨i,hi,lg,rfl⟩⟩
    refine mem_biUnion.mpr ⟨p,mem,mem_image.mpr ⟨s,mem_filter.mpr
      ⟨hs,List.take_prefix _ _⟩,?_⟩⟩
    exact congrArg (fun j => (g s).take j) (List.length_take_of_le lg)
  rw [Nat.mul_comm]
  exact (card_le_card sub).trans (size_union (fun p _ => bound p))

theorem by_count {U : Finset α} (hb : Batch U k R) (hf : Free R f) (hl : 0 < L) :
    ∃ g, FromMenu U L R g ∧ cost R g ≤ max 1 (R.card/(L+1)) * cost R f := by
  have lt : R.card/(L+1) < R.card := Nat.div_lt_self (card_pos.mpr hb.1) (by omega)
  have h := Nat.lt_mul_div_succ R.card (show 0 < L+1 by omega)
  obtain ⟨g,hg,ok⟩ := preserve hb hf h lt
  exact ⟨g,hg,preserve_cost (fun s hs => (hf s hs).len.trans ((hg.free hb s hs).len.symm)) ok⟩

end OrderMenus

/- Bounded -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {k L N b : ℕ}

theorem capped_upper (lo : 2^b ≤ L) (hl : 1 ≤ L) (k N : ℕ) :
    CappedUpper 256 k L b N := by
  intro β inst U R hb size f hf
  by_cases h : k*L ≤ N*(b+1)
  · obtain ⟨g,hg,cap⟩ := upper lo k U R hb f hf
    refine ⟨g,hg,?_⟩
    unfold scale
    rw [min_eq_left h]
    calc
      _ = L*((b+1)*cost R g) := by ring
      _ ≤ L*(256*(k+b+1)*cost R f) := Nat.mul_le_mul_left _ cap
      _ = 256*((b+1)*L+k*L)*cost R f := by ring
  · obtain ⟨g,hg,cap⟩ := by_count hb hf hl
    refine ⟨g,hg,?_⟩
    let d := R.card/(L+1)
    have hd : L * max 1 d ≤ L+N := by
      have e : (L+1)*d ≤ N := (Nat.mul_div_le _ _).trans size
      rw [Nat.add_mul,one_mul] at e
      by_cases hd : 1 ≤ d
      · rw [max_eq_right hd]; omega
      · rw [max_eq_left (by omega),Nat.mul_one]; omega
    unfold scale
    rw [min_eq_right (le_of_not_ge h)]
    calc
      _ ≤ (b+1)*L * (max 1 d * cost R f) := Nat.mul_le_mul_left _ cap
      _ = (b+1)*(L*max 1 d) * cost R f := by ring
      _ ≤ (b+1)*(L+N) * cost R f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = 1*((b+1)*L+N*(b+1))*cost R f := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1 ≤ 256))

private theorem rounded_scale (k L b N : ℕ) (hl : 1 ≤ L) :
    scale k L b N ≤ (65 + 64*min (k/(40*(b+1))) (N/(64*L))) * ((b+1)*L) := by
  let B := b+1
  let m := min (k/(40*B)) (N/(64*L))
  have aux : min (k*L) (N*B) ≤ (64*m+64)*(B*L) := by
    by_cases h : k/(40*B) ≤ N/(64*L)
    · have e : m = k/(40*B) := min_eq_left h
      have hk := Nat.lt_div_mul_add (a := k) (b := 40*B) (by unfold B; omega)
      rw [← e] at hk
      calc
        _ ≤ k*L := Nat.min_le_left _ _
        _ ≤ (m*(40*B)+40*B)*L := Nat.mul_le_mul_right _ hk.le
        _ = 40*((m+1)*(B*L)) := by ring
        _ ≤ 64*((m+1)*(B*L)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    · have e : m = N/(64*L) := min_eq_right (le_of_not_ge h)
      have hn := Nat.lt_div_mul_add (a := N) (b := 64*L) (by omega)
      rw [← e] at hn
      calc
        _ ≤ N*B := Nat.min_le_right _ _
        _ ≤ (m*(64*L)+64*L)*B := Nat.mul_le_mul_right _ hn.le
        _ = _ := by ring
  change B*L+min (k*L) (N*B) ≤ (65+64*m)*(B*L)
  exact (Nat.add_le_add_left aux (B*L)).trans_eq (by ring)

theorem capped_lower (hi : L < 2^(b+1)) (hl : 1 ≤ L) (hn : 1 ≤ N) (k : ℕ) :
    CappedLower 8192 k L b N := by
  let B := b+1
  let m := min (k/(40*B)) (N/(64*L))
  have sr : scale k L b N ≤ (65+64*m)*(B*L) := rounded_scale k L b N hl
  by_cases hm : 1 ≤ m
  · have fit : m*(40*B) ≤ k :=
      (Nat.le_div_iff_mul_le (by unfold B; omega : 0 < 40*B)).mp (Nat.min_le_left _ _)
    have fit' : m*(64*L) ≤ N :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 64*L)).mp (Nat.min_le_right _ _)
    obtain ⟨α,inst,U,R,hb,size,f,hf,cap⟩ := witness (by unfold B; omega : 1 ≤ B) hl hi.le hm fit
    refine ⟨α,inst,U,R,hb,by rw [size,Nat.mul_comm]; exact fit',f,hf,?_⟩
    intro g hg
    calc
      _ ≤ ((65+64*m)*(B*L))*cost R f := Nat.mul_le_mul_right _ sr
      _ ≤ ((129*m)*(B*L))*cost R f :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 129*(B*L)*(m*cost R f) := by ring
      _ ≤ 129*(B*L)*(42*cost R g) := Nat.mul_le_mul_left _ (cap g hg)
      _ = 5418*(B*L)*cost R g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (B*L) (by decide : 5418 ≤ 8192))
  · obtain ⟨α,inst,U,R,hb,size,f,hf,cap⟩ := single k L
    refine ⟨α,inst,U,R,hb,size.trans_le hn,f,hf,?_⟩
    intro g hg
    exact Nat.mul_le_mul (sr.trans (Nat.mul_le_mul_right (B*L) (by omega))) (cap g hg)

theorem by_batch : CappedClaim := by
  refine ⟨8192, by decide, ?_⟩
  intro k L N hk hl hn
  have lo := Nat.log2_self_le (show L ≠ 0 by omega)
  have hi : L < 2 ^ (L.log2+1) := Nat.lt_log2_self
  refine ⟨_,lo,hi,?_,capped_lower hi hl hn k⟩
  intro β inst U R hb size f hf
  obtain ⟨g,hg,cap⟩ := capped_upper lo hl k N U R hb size f hf
  exact ⟨g,hg,cap.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 256 ≤ 8192)))⟩

end OrderMenus

/- Pair -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {d k m : ℕ} {a b c : List α}
  {C S T : Finset α} {O : Finset (List α)}

theorem node_pre {p : List α} (h : p ∈ nodes a) : p <+: a :=
  List.prefix_iff_eq_take.mpr (node_take h).2.2.symm

theorem shallow (h : ∀ p ∈ O, p ∈ nodes a → p.length ≤ d) :
    (O ∩ nodes a).card ≤ d := by
  have sub : O ∩ nodes a ⊆ nodes (a.take d) := by
    intro p hp
    obtain ⟨ho,ha⟩ := mem_inter.mp hp
    obtain ⟨pos,len,eq⟩ := node_take ha
    have le := h p ho ha
    refine node_iff.mpr ⟨p.length,pos,by rw [List.length_take]; omega,?_⟩
    rw [List.take_take, Nat.min_eq_left le,eq]
  exact (card_le_card sub).trans (by rw [nodes_card,List.length_take]; omega)

theorem split_paths (h : a.take d ≠ b.take d) {p : List α}
    (ha : p ∈ nodes a) (hb : p ∈ nodes b) : p.length < d := by
  by_contra! le
  have e := congrArg (List.take d) ((node_take ha).2.2.trans (node_take hb).2.2.symm)
  simp only [List.take_take,Nat.min_eq_left le] at e
  exact h e

theorem extend_core {p : List α} (nd : p.Nodup) (sub : p.toFinset ⊆ C) :
    ∃ c, Orders C c ∧ p <+: c := by
  refine ⟨p ++ (C \ p.toFinset).toList,?_,List.prefix_append _ _⟩
  have h := Orders.join (show Orders p.toFinset p from ⟨nd,rfl⟩)
    (orderList (C \ p.toFinset)) sdiff_disjoint.symm
  rwa [union_sdiff_of_subset sub] at h

/-- With all other paths held fixed, a nonterminal split inside an isolated
    pair can be improved. O is the entire set of nodes of the other paths. -/
theorem improve (lens : a.length = k) (lent : b.length = k) (nd : a.Nodup)
    (size : C.card + 1 = k) (long : 2*m+2 ≤ k)
    (common : ∀ x ∈ a, x ∈ b → x ∈ C)
    (os : ∀ p ∈ O, p ∈ nodes a → p.length ≤ m)
    (ot : ∀ p ∈ O, p ∈ nodes b → p.length ≤ m)
    (diff : a.take (k-1) ≠ b.take (k-1)) :
    ∃ c, Orders C c ∧ (O ∪ nodes c).card + 2 < (O ∪ nodes a ∪ nodes b).card := by
  have ha := card_union_add_card_inter O (nodes a)
  have hb := card_union_add_card_inter (O ∪ nodes a) (nodes b)
  rw [nodes_card,lens] at ha
  rw [nodes_card,lent] at hb
  by_cases same : a.take m = b.take m
  · have sub : (a.take m).toFinset ⊆ C := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have hx' := List.mem_of_mem_take hx
      rw [same] at hx
      exact common x hx' (List.mem_of_mem_take hx)
    obtain ⟨c,ord,pre⟩ := extend_core nd.take sub
    refine ⟨c,ord,?_⟩
    have hc := card_union_add_card_inter O (nodes c)
    rw [nodes_card,ord.len] at hc
    have cov : O ∩ nodes a ⊆ O ∩ nodes c := by
      intro p hp
      obtain ⟨ho,hp⟩ := mem_inter.mp hp
      have le := os _ ho hp
      have pref := (below (node_pre hp) (List.take_prefix m a) (by rw [List.length_take]; omega)).trans pre
      exact mem_inter.mpr ⟨ho,node_iff.mpr ⟨_,(node_take hp).1,pref.length_le,
        (List.prefix_iff_eq_take.mp pref).symm⟩⟩
    have := card_le_card cov
    have cap : ((O ∪ nodes a) ∩ nodes b).card ≤ k-2 := by
      apply shallow
      intro p hp pb
      rcases mem_union.mp hp with h|h
      · have := ot p h pb; omega
      · have := split_paths diff h pb; omega
    omega
  · have first := shallow os
    have cap : ((O ∪ nodes a) ∩ nodes b).card ≤ m := by
      apply shallow
      intro p hp pb
      rcases mem_union.mp hp with h|h
      · exact ot p h pb
      · exact (split_paths same h pb).le
    refine ⟨C.toList,orderList C,?_⟩
    have h := card_union_le O (nodes C.toList)
    rw [nodes_card,length_toList] at h
    omega

theorem new_path (ord : Orders C c) (sub : C ⊆ S) (h : S.card = C.card+1) :
    ∃ w, Orders S w ∧ ∃ v : Finset (List α), v.card ≤ 1 ∧ nodes w ⊆ nodes c ∪ v := by
  let q := (S \ C).toList
  have hq : Orders (S \ C) q := orderList _
  have ok := ord.join hq sdiff_disjoint.symm
  rw [union_sdiff_of_subset sub] at ok
  refine ⟨c++q,ok,(nodes q).image (c ++ ·),card_image_le.trans ?_,nodes_append⟩
  rw [nodes_card,hq.len]
  have := card_sdiff_add_card_eq_card sub
  omega

theorem improve_pair {R : Finset (Finset α)} {g : Layout α}
    (free : Free (insert S (insert T R)) g) (outside : S ∉ insert T R) (out' : T ∉ R)
    (hS : S.card = k) (hT : T.card = k) (size : (S ∩ T).card + 1 = k)
    (long : 2*m+2 ≤ k)
    (iso : ∀ t ∈ R, (t ∩ S).card ≤ m ∧ (t ∩ T).card ≤ m)
    (diff : (g S).take (k-1) ≠ (g T).take (k-1)) :
    ∃ f, Free (insert S (insert T R)) f ∧
      cost (insert S (insert T R)) f < cost (insert S (insert T R)) g := by
  let O := R.biUnion fun t => nodes (g t)
  have hs := free _ (mem_insert_self S _)
  have ht := free T (by simp)
  have rest : Free R g := fun t h => free t (mem_insert_of_mem (mem_insert_of_mem h))
  have sep : ∀ s, Orders s (g s) → (∀ t ∈ R, (t ∩ s).card ≤ m) →
      ∀ p ∈ O, p ∈ nodes (g s) → p.length ≤ m := by
    intro s ord sm p hp ps
    obtain ⟨t,tr,pt⟩ := mem_biUnion.mp hp
    have sub : p.toFinset ⊆ t ∩ s := by
      intro x hx
      have h := List.mem_toFinset.mp hx
      exact mem_inter.mpr ⟨((rest t tr).mem x).mp ((node_pre pt).subset h),
        (ord.mem x).mp ((node_pre ps).subset h)⟩
    have e := (card_le_card sub).trans (sm t tr)
    rwa [List.toFinset_card_of_nodup (ord.1.sublist (node_pre ps).sublist)] at e
  obtain ⟨c,hc,better⟩ := improve (hs.len.trans hS) (ht.len.trans hT) hs.1 size long
    (fun x hx hy => mem_inter.mpr ⟨(hs.mem x).mp hx,(ht.mem x).mp hy⟩)
    (sep S hs (fun t h => (iso t h).1)) (sep T ht (fun t h => (iso t h).2)) diff
  obtain ⟨a,oa,A,sa,na⟩ := new_path hc inter_subset_left (hS.trans size.symm)
  obtain ⟨b,ob,B,sb,nb⟩ := new_path hc inter_subset_right (hT.trans size.symm)
  let f : Layout α := fun t => if t = T then b else if t = S then a else g t
  have ne : S ≠ T := fun h => outside (mem_insert.mpr (Or.inl h))
  have fs : f S = a := by simp [f,ne]
  have ft : f T = b := by simp [f]
  have fr : ∀ t ∈ R, f t = g t := by
    intro t h
    have ht' : t ≠ T := by rintro rfl; exact out' h
    have hs' : t ≠ S := by rintro rfl; exact outside (mem_insert_of_mem h)
    simp [f,ht',hs']
  refine ⟨f,?_,?_⟩
  · intro t h
    rcases mem_insert.mp h with rfl|h
    · rwa [fs]
    rcases mem_insert.mp h with rfl|h
    · rwa [ft]
    rw [fr t h]; exact rest t h
  have e : R.biUnion (fun t => nodes (f t)) = O :=
    biUnion_congr rfl (fun t h => by rw [fr t h])
  have sub : nodes a ∪ (nodes b ∪ O) ⊆ (O ∪ nodes c) ∪ (A ∪ B) := by
    intro p hp
    rcases mem_union.mp hp with pa|hp
    · have := mem_union.mp (na pa)
      simp only [mem_union]; tauto
    · rcases mem_union.mp hp with pb|po
      · have := mem_union.mp (nb pb)
        simp only [mem_union]; tauto
      · exact mem_union_left _ (mem_union_left _ po)
  have cc := (card_le_card sub).trans (card_union_le _ _)
  have bc := card_union_le A B
  unfold cost
  rw [biUnion_insert,biUnion_insert,fs,ft,e,biUnion_insert,biUnion_insert]
  change _ < (nodes (g S) ∪ (nodes (g T) ∪ O)).card
  rw [show nodes (g S) ∪ (nodes (g T) ∪ O) = O ∪ nodes (g S) ∪ nodes (g T) by ac_rfl]
  omega

end OrderMenus

/- Sharp -/
set_option autoImplicit false
namespace OrderMenus
open Finset

/-- Each designated pair would like a different public symbol to be last. -/
structure Pairs (α : Type) [DecidableEq α] (m k : ℕ) where
  x : Fin m → α
  A : Fin m → Finset α
  B : Fin m → Finset α
  a : ∀ i, (A i).card = k
  b : ∀ i, (B i).card = k
  both : ∀ i, (A i ∩ B i).card + 1 = k
  all : ∀ i j, x j ∈ A i
  other : ∀ i j, x j ∈ B i ↔ i ≠ j
  isolated : ∀ i j, i ≠ j → ∀ s ∈ ({A i, B i} : Finset _), ∀ t ∈ ({A j, B j} : Finset _),
    (s ∩ t).card ≤ m
  long : 2*m + 2 ≤ k

namespace Pairs
variable {α : Type} [DecidableEq α] {m k L : ℕ} (H : Pairs α m k)
def pair (i : Fin m) : Finset (Finset α) := {H.A i,H.B i}
def rows := univ.biUnion H.pair

theorem ne (i : Fin m) : H.A i ≠ H.B i :=
  fun eq => (H.other i i).mp (eq ▸ H.all i i) rfl

theorem card (i : Fin m) {s : Finset α} (hs : s ∈ H.pair i) : s.card = k := by
  rcases mem_insert.mp hs with rfl|h
  · exact H.a _
  · rw [mem_singleton.mp h]; exact H.b _

theorem unique (i j : Fin m) (h : i ≠ j) : Disjoint (H.pair i) (H.pair j) := by
  apply disjoint_left.mpr
  intro s hi hj
  have hs := H.isolated i j h s hi s hj
  rw [inter_self,H.card i hi] at hs
  have := H.long
  omega

theorem size : H.rows.card = 2*m := by
  rw [rows,card_biUnion (fun i _ j _ h => H.unique i j h)]
  simp [pair,H.ne,Nat.mul_comm]

theorem ma (i : Fin m) : H.A i ∈ H.rows := mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self _ _⟩
theorem mb (i : Fin m) : H.B i ∈ H.rows := mem_biUnion.mpr ⟨i,mem_univ _,by simp [pair]⟩

theorem batch (hm : 0 < m) : Batch (H.rows.biUnion id) k H.rows := by
  refine ⟨card_pos.mp (by rw [H.size];omega),?_⟩
  intro s hs
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
  exact ⟨fun x hx => mem_biUnion.mpr ⟨s,hs,hx⟩, H.card i hi⟩

theorem demand {g : Layout α} (fg : Free H.rows g) (i : Fin m)
    (same : (g (H.A i)).take (k-1) = (g (H.B i)).take (k-1))
    {w : List α} (e : g (H.A i) = w.filter (· ∈ H.A i)) :
    ∃ q, q <+: w ∧ ∀ j, H.x j ∈ q ↔ i ≠ j := by
  let p := (g (H.A i)).take (k-1)
  have ord := fg _ (H.ma i)
  have len : (g (H.A i)).length = k := ord.len.trans (H.a i)
  have pref : p <+: w.filter (· ∈ H.A i) := by rw [← e];exact List.take_prefix _ _
  have sub : p.toFinset ⊆ H.A i ∩ H.B i := by
    intro x hx
    have h := List.mem_toFinset.mp hx
    have ha := (ord.mem _).mp (List.mem_of_mem_take h)
    unfold p at h
    rw [same] at h
    exact mem_inter.mpr ⟨ha,((fg _ (H.mb i)).mem x).mp (List.mem_of_mem_take h)⟩
  have eq : p.toFinset = H.A i ∩ H.B i := by
    apply eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup (show p.Nodup from ord.1.take)]
    have := H.both i
    unfold p
    rw [List.length_take,len]
    omega
  obtain ⟨q,hq,eq'⟩ := lift_prefix pref
  refine ⟨q,hq,fun j => ?_⟩
  have ok : H.x j ∈ p ↔ H.x j ∈ q := by
    rw [← eq',List.mem_filter,decide_eq_true_eq,and_iff_left (H.all i j)]
  rw [← ok,← List.mem_toFinset,eq,mem_inter,H.other,and_iff_right (H.all _ _)]

theorem bad {g : Layout α} (fg : Free H.rows g) {U : Finset α}
    (mg : FromMenu U L H.rows g) (small : L < m) :
    ∃ i, (g (H.A i)).take (k-1) ≠ (g (H.B i)).take (k-1) := by
  by_contra! h
  obtain ⟨M,cap,_,sel⟩ := mg
  choose w hw eq using fun i => sel _ (H.ma i)
  have inj : Function.Injective w := by
    intro i j e
    obtain ⟨p,hp,mp⟩ := H.demand fg i (h i) (eq i)
    obtain ⟨q,hq,mq⟩ := H.demand fg j (h j) (eq j)
    rw [e] at hp
    by_contra ne
    rcases le_total p.length q.length with le|le
    · exact (mq j).mp ((below hp hq le).subset ((mp j).mpr ne)) rfl
    · exact (mp i).mp ((below hq hp le).subset ((mq i).mpr (Ne.symm ne))) rfl
  have le : (univ : Finset (Fin m)).card ≤ M.card :=
    card_le_card_of_injOn w (fun i _ => hw i) inj.injOn
  simp only [card_univ,Fintype.card_fin] at le
  omega

theorem improve_menu (small : L < m) (g : Layout α)
    (mg : FromMenu (H.rows.biUnion id) L H.rows g) :
    ∃ f, Free H.rows f ∧ cost H.rows f < cost H.rows g := by
  have fg := mg.free (H.batch (by omega))
  obtain ⟨i,diff⟩ := H.bad fg mg small
  let R := (univ.erase i).biUnion H.pair
  have eq : H.rows = insert (H.A i) (insert (H.B i) R) := by
    unfold rows
    conv => lhs; arg 1; rw [← insert_erase (mem_univ i)]
    rw [biUnion_insert]
    change H.pair i ∪ R = _
    simp [pair]
  have out : ∀ s ∈ H.pair i, s ∉ R := by
    intro s h hr
    obtain ⟨j,hj,sj⟩ := mem_biUnion.mp hr
    exact disjoint_left.mp (H.unique _ _ (mem_erase.mp hj).1) sj h
  have os : H.A i ∉ insert (H.B i) R :=
    fun h => out _ (mem_insert_self _ _) ((mem_insert.mp h).resolve_left (H.ne i))
  have ot : H.B i ∉ R := out _ (by simp [pair])
  rw [eq] at fg ⊢
  refine improve_pair fg os ot (H.a i) (H.b i) (H.both i) H.long ?_ diff
  intro t ht
  obtain ⟨j,hj,tj⟩ := mem_biUnion.mp ht
  have h := H.isolated j i (mem_erase.mp hj).1 t tj
  exact ⟨h _ (by simp),h _ (by simp)⟩

theorem strict (small : L < m) :
    ∃ f, Free H.rows f ∧ ∀ g, FromMenu (H.rows.biUnion id) L H.rows g →
      cost H.rows f < cost H.rows g := by
  classical
  have ex : ∃ n, ∃ f, Free H.rows f ∧ cost H.rows f = n :=
    ⟨_,fun s => s.toList,fun _ _ => orderList _,rfl⟩
  obtain ⟨f,hf,eq⟩ := Nat.find_spec ex
  refine ⟨f,hf,fun g mg => ?_⟩
  obtain ⟨f',h',lt⟩ := H.improve_menu small g mg
  rw [eq]
  exact lt_of_le_of_lt (Nat.find_min' ex ⟨f',h',rfl⟩) lt

end Pairs

abbrev Token (m : ℕ) := Sum (Fin m) (Fin m × ℕ)

theorem make_pairs (m k : ℕ) (long : 2*m+2 ≤ k) :
    Nonempty (Pairs (Token m) m k) := by
  let x : Fin m → Token m := Sum.inl
  let y : Fin m → ℕ → Token m := fun i j => Sum.inr (i,j)
  let X := univ.image x
  let Y := fun i => (range (k-m)).image (y i)
  let A := fun i => X ∪ Y i
  let B := fun i => insert (y i (k-m)) ((A i).erase (x i))
  have mx (i j : Fin m) : x j ∈ A i := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have ax : X.card = m := by
    rw [show X = univ.image x from rfl,card_image_of_injective _ (by unfold x;exact Sum.inl_injective)]
    simp
  have ay (i : Fin m) : (A i).card = k := by
    have dis : Disjoint X (Y i) := by
      apply disjoint_left.mpr
      intro z hx hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,h⟩ := mem_image.mp hy
      cases h
    have inj : Function.Injective (y i) := fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
    unfold A Y
    rw [card_union_of_disjoint dis,ax,card_image_of_injective _ inj,card_range]
    omega
  have miss (i : Fin m) : y i (k-m) ∉ A i := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨_,_,e⟩ := mem_image.mp h; cases e
    · obtain ⟨u,hu,e⟩ := mem_image.mp h
      exact (Nat.ne_of_lt (mem_range.mp hu)) (congrArg Prod.snd (Sum.inr.inj e))
  have labels_of (i : Fin m) : ∀ s ∈ ({A i,B i} : Finset _), ∀ z ∈ s, z ∈ X ∨ ∃ j, z = y i j := by
    have aux : ∀ z ∈ A i, z ∈ X ∨ ∃ j, z = y i j := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact Or.inl h
      · obtain ⟨u,_,rfl⟩ := mem_image.mp h
        exact Or.inr ⟨_,rfl⟩
    intro s hs z hz
    rcases mem_insert.mp hs with rfl|h
    · exact aux _ hz
    rw [mem_singleton.mp h] at hz
    rcases mem_insert.mp hz with e|h
    · exact Or.inr ⟨_,e⟩
    · exact aux _ (mem_erase.mp h).2
  refine ⟨⟨x,A,B,ay,?_,?_,mx,?_,?_,long⟩⟩
  · intro i
    have h : y i (k-m) ∉ (A i).erase (x i) := fun h => miss i (mem_erase.mp h).2
    unfold B
    rw [card_insert_of_notMem h,card_erase_of_mem (mx _ _),ay]
    omega
  · intro i
    have e : A i ∩ B i = (A i).erase (x i) := by
      ext z
      constructor
      · intro h
        obtain ⟨ha,hb⟩ := mem_inter.mp h
        exact (mem_insert.mp hb).resolve_left (by intro he; rw [he] at ha; exact miss i ha)
      · intro h
        exact mem_inter.mpr ⟨(mem_erase.mp h).2,mem_insert_of_mem h⟩
    rw [e,card_erase_of_mem (mx _ _),ay]
    omega
  · intro i j
    have mem := mx i j
    unfold B
    rw [mem_insert,mem_erase,and_iff_left mem]
    simp [x,y,ne_comm]
  · intro i j diff s hs t ht
    have sub : s ∩ t ⊆ X := by
      intro z hz
      by_contra no
      obtain ⟨u,eu⟩ := (labels_of i s hs z (mem_inter.mp hz).1).resolve_left no
      obtain ⟨v,ev⟩ := (labels_of j t ht z (mem_inter.mp hz).2).resolve_left no
      exact diff (congrArg Prod.fst (Sum.inr.inj (eu.symm.trans ev)))
    exact (card_le_card sub).trans_eq ax

theorem sharp : SharpClaim := by
  intro k L _ long
  obtain ⟨H⟩ := make_pairs (L+1) k long
  exact ⟨Token (L+1),inferInstance,_,H.rows,H.batch (by omega),H.size,H.strict (by omega)⟩

end OrderMenus

/- Minima -/
set_option autoImplicit false
namespace OrderMenus
open Finset
variable {α : Type} [DecidableEq α] {k L F M a b : ℕ}
  {U : Finset α} {R : Finset (Finset α)}

theorem best_of_exists (R : Finset (Finset α)) {P : Layout α → Prop} (h : ∃ f, P f) :
    ∃ n, Best R P n := by
  classical
  obtain ⟨f,hf⟩ := h
  have ex : ∃ n, ∃ g, P g ∧ cost R g = n := ⟨_,f,hf,rfl⟩
  exact ⟨_,Nat.find_spec ex,fun g hg => Nat.find_min' ex ⟨g,hg,rfl⟩⟩

theorem minima (U : Finset α) (R : Finset (Finset α)) (hl : 1 ≤ L) : ∃ F M, Optima U R L F M := by
  have ex : ∃ f, Free R f := ⟨Finset.toList,fun _ _ => orderList _⟩
  let g := fun s : Finset α => U.toList.filter (· ∈ s)
  have menu : FromMenu U L R g :=
    ⟨{U.toList},by simpa using hl,by simpa using orderList U,
      fun _ _ => ⟨U.toList,mem_singleton_self _,rfl⟩⟩
  obtain ⟨F,hF⟩ := best_of_exists R ex
  obtain ⟨M,hM⟩ := best_of_exists R (show ∃ g, FromMenu U L R g from ⟨g,menu⟩)
  exact ⟨F,M,hF,hM⟩

theorem Optima.up (h : Optima U R L F M)
    (bound : ∀ f, Free R f → ∃ g, FromMenu U L R g ∧ a*cost R g ≤ b*cost R f) :
    a*M ≤ b*F := by
  obtain ⟨f,hf,rfl⟩ := h.1.1
  obtain ⟨g,hg,cap⟩ := bound f hf
  exact (Nat.mul_le_mul_left _ (h.2.2 g hg)).trans cap

theorem Optima.down (h : Optima U R L F M) {f : Layout α} (hf : Free R f)
    (bound : ∀ g, FromMenu U L R g → a*cost R f ≤ b*cost R g) :
    a*F ≤ b*M := by
  obtain ⟨g,hg,rfl⟩ := h.2.1
  exact (Nat.mul_le_mul_left _ (h.1.2 f hf)).trans (bound g hg)

theorem Optima.count (h : Optima U R L F M) (hb : Batch U k R) (hl : 1 ≤ L) :
    k ≤ F ∧ F ≤ M ∧ M ≤ max 1 (R.card/(L+1)) * F := by
  obtain ⟨f,hf,rfl⟩ := h.1.1
  obtain ⟨g,hg,rfl⟩ := h.2.1
  obtain ⟨g',hg',cap⟩ := by_count hb hf hl
  exact ⟨cost_ge hb hf,h.1.2 g (hg.free hb),(h.2.2 g' hg').trans cap⟩

theorem ratios : RatioClaim := by
  intro k L hk hl
  have lo := Nat.log2_self_le (show L ≠ 0 by omega)
  have hi : L < 2 ^ (L.log2+1) := Nat.lt_log2_self
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro β inst U R hb
    obtain ⟨F,M,h⟩ := minima U R hl
    obtain ⟨fk,fm,cap⟩ := h.count hb hl
    refine ⟨F,M,h,by omega,fm,fun e => ?_⟩
    have le : R.card/(L+1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    rw [max_eq_left (by omega),Nat.one_mul] at cap
    omega
  · intro β inst U R hb _ F M h
    exact h.up (upper lo k U R hb)
  · obtain ⟨β,inst,U,R,hb,f,hf,cap⟩ := lower hl hi k
    obtain ⟨F,M,h⟩ := minima U R hl
    exact ⟨β,inst,U,R,hb,trivial,F,M,h,h.down hf cap⟩
  · intro N hn
    constructor
    · intro β inst U R hb size F M h
      exact h.up (capped_upper lo hl k N U R hb size)
    · obtain ⟨β,inst,U,R,hb,size,f,hf,cap⟩ := capped_lower hi hl hn k
      obtain ⟨F,M,h⟩ := minima U R hl
      exact ⟨β,inst,U,R,hb,size,F,M,h,h.down hf cap⟩
  · intro long
    obtain ⟨β,inst,U,R,hb,size,f,hf,cap⟩ := sharp k L hl (by omega)
    obtain ⟨F,M,h⟩ := minima U R hl
    obtain ⟨g,hg,e⟩ := h.2.1
    exact ⟨β,inst,U,R,hb,by omega,F,M,h,(h.1.2 f hf).trans_lt ((cap g hg).trans_eq e)⟩

end OrderMenus

/- Acceptance against the statement at the top of the file. -/
theorem OrderMenus.accepted : OrderMenus.Claim := OrderMenus.tradeoff
#print axioms OrderMenus.tree_of_layout
#print axioms OrderMenus.cut
#print axioms OrderMenus.avg_front
#print axioms OrderMenus.retained
#print axioms OrderMenus.fork_step
#print axioms OrderMenus.common_menus
#print axioms OrderMenus.round_layout
#print axioms OrderMenus.upper
#print axioms OrderMenus.next_petal
#print axioms OrderMenus.few_hits
#print axioms OrderMenus.early
#print axioms OrderMenus.Hard.free_price
#print axioms OrderMenus.Hard.menu_price
#print axioms OrderMenus.witness
#print axioms OrderMenus.lower
#print axioms OrderMenus.tradeoff
#print axioms OrderMenus.accepted
#check OrderMenus.accepted
theorem OrderMenus.acceptedCapped : OrderMenus.CappedClaim := OrderMenus.by_batch
#print axioms OrderMenus.anchors
#print axioms OrderMenus.preserve
#print axioms OrderMenus.preserve_cost
#print axioms OrderMenus.by_count
#print axioms OrderMenus.capped_upper
#print axioms OrderMenus.capped_lower
#print axioms OrderMenus.by_batch
#print axioms OrderMenus.acceptedCapped
#check OrderMenus.acceptedCapped
theorem OrderMenus.acceptedSharp : OrderMenus.SharpClaim := OrderMenus.sharp
#print axioms OrderMenus.improve
#print axioms OrderMenus.improve_pair
#print axioms OrderMenus.Pairs.demand
#print axioms OrderMenus.Pairs.bad
#print axioms OrderMenus.Pairs.strict
#print axioms OrderMenus.make_pairs
#print axioms OrderMenus.sharp
#print axioms OrderMenus.acceptedSharp
#check OrderMenus.acceptedSharp
theorem OrderMenus.acceptedRatios : OrderMenus.RatioClaim := OrderMenus.ratios
#print axioms OrderMenus.minima
#print axioms OrderMenus.Optima.count
#print axioms OrderMenus.ratios
#print axioms OrderMenus.acceptedRatios
#check OrderMenus.acceptedRatios
