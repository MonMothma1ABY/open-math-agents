import FormalConjectures.ErdosProblems.«813»

/-!
# Erdős 813 at order 22

Author: MonMothma1ABY, using Codex (GPT-6).
This file proves `Order22.h22_exact : Erdos813.h 22 = 5` from the pinned definitions.
It needs no external SAT certificates, numerical conjectures or lower bounds at other orders.

* The upper witness is the circulant with distances 1, 2, 3, 4, 6, 7, 8.
* For the lower bound we double-count common neighborhoods in the complement.
  Seven vertices always contain an independent triple. This limits the number
  and adjacency of vertices which complete an edge inside a fixed neighborhood.

References:
* Erdős Problem 813, https://www.erdosproblems.com/813
* Matija Bucić and Benny Sudakov, Large independent sets from local considerations,
  https://arxiv.org/abs/2007.03667, especially the forbidden configurations in Lemma 3.6.
* Earlier finite computations through order 18, https://www.erdosproblemaday.com/report/813
* Formal Conjectures, commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

/-
# A cyclic witness on 22 vertices for Erdős problem 813

Vertices are numbered from 0 through 21. Two vertices are adjacent when
their circular distance belongs to {1, 2, 3, 4, 6, 7, 8}. The proof checks
both forbidden configurations by a descending search with early pruning.
All finite evaluations are performed by the Lean kernel.
-/

namespace Finite813

open Finset SimpleGraph Erdos813

/-- A bit at each positive ordinary difference giving the desired circular distances. -/
def jump (d : ℕ) : Bool := ((4047326 : ℕ) >>> d) &&& 1 == 1

def edge (i j : ℕ) : Bool := jump (i - j) || jump (j - i)

theorem edge_spec : ∀ i j : Fin 22, edge i.val j.val = true ↔
    min (Nat.dist i.val j.val) (22 - Nat.dist i.val j.val) ∈
      ([1, 2, 3, 4, 6, 7, 8] : List ℕ) := by decide +kernel

def witness : SimpleGraph (Fin 22) where
  Adj i j := edge i.val j.val = true
  symm.symm := by
    intro i j h
    simpa only [edge, Bool.or_comm] using h
  loopless.irrefl := by
    intro i
    simp [edge, jump]

/-- A search state records the exclusive upper bound, the number of further
vertices wanted and the list of vertices already selected. -/
def excludes (accept : ℕ → List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, k, _ => k != 0
  | _ + 1, 0, _ => false
  | n + 1, k + 1, l =>
    ((!accept n l || excludes accept n k (n :: l)) && excludes accept n (k + 1) l)

def cliqueStep (x : ℕ) (l : List ℕ) : Bool :=
  l.all fun y => edge x y

def noTriangleStep (x : ℕ) (l : List ℕ) : Bool :=
  l.all fun y => !edge x y || l.all fun z => !edge x z || !edge y z

set_option maxHeartbeats 8000000 in
theorem noSix : excludes cliqueStep 22 6 [] = true := by decide +kernel

set_option maxHeartbeats 18000000 in
theorem noSeven : excludes noTriangleStep 22 7 [] = true := by decide +kernel

/-- If all descending extensions inside a fixed set pass the local test, the
search cannot rule out a choice from that set. -/
theorem search_complete (accept : ℕ → List ℕ → Bool) (S : Finset (Fin 22))
    (hstep : ∀ x ∈ S, ∀ l : List ℕ,
      (∀ y ∈ l, ∃ v ∈ S, v.val = y ∧ x.val < y) → accept x.val l = true)
    (n k : ℕ) (l : List ℕ) (s : Finset (Fin 22)) (hs : s ⊆ S)
    (hsmall : ∀ v ∈ s, v.val < n)
    (hlarge : ∀ y ∈ l, ∃ v ∈ S, v.val = y ∧ n ≤ y)
    (hcard : k ≤ s.card) : excludes accept n k l = false := by
  induction n generalizing k l s with
  | zero =>
    have hempty : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun v hv => Nat.not_lt_zero _ (hsmall v hv)
    have : k = 0 := by simpa [hempty] using hcard
    simp [excludes, this]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hold : ∀ y ∈ l, ∃ v ∈ S, v.val = y ∧ n < y := hlarge
      by_cases h : ∃ x ∈ s, x.val = n
      · obtain ⟨x, hx, rfl⟩ := h
        have hnext := hstep x (hs hx) l hold
        have hrec : excludes accept x.val k (x.val :: l) = false := by
          refine ih _ _ (s.erase x) (Subset.trans (erase_subset _ _) hs) ?_ ?_ ?_
          · intro v hv
            obtain ⟨hne, hmem⟩ := mem_erase.mp hv
            exact lt_of_le_of_ne (Nat.le_of_lt_succ (hsmall v hmem))
              (fun he => hne (Fin.ext he))
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨x, hs hx, rfl, le_rfl⟩
            obtain ⟨v, hv, he, hlt⟩ := hold y hy
            exact ⟨v, hv, he, hlt.le⟩
          · rw [card_erase_of_mem hx]
            omega
        simp [excludes, hnext, hrec]
      · have hrec : excludes accept n (k + 1) l = false := by
          refine ih _ _ s hs ?_ ?_ hcard
          · intro v hv
            exact lt_of_le_of_ne (Nat.le_of_lt_succ (hsmall v hv))
              (fun he => h ⟨v, hv, he⟩)
          · intro y hy
            obtain ⟨v, hv, he, hlt⟩ := hold y hy
            exact ⟨v, hv, he, hlt.le⟩
        simp [excludes, hrec]

theorem small_of_search (accept : ℕ → List ℕ → Bool) (k : ℕ)
    (checked : excludes accept 22 k [] = true) (S : Finset (Fin 22))
    (hstep : ∀ x ∈ S, ∀ l : List ℕ,
      (∀ y ∈ l, ∃ v ∈ S, v.val = y ∧ x.val < y) → accept x.val l = true) :
    S.card < k := by
  by_contra! hk
  have hfail := search_complete accept S hstep 22 k [] S (Subset.refl _)
    (fun v _ => v.isLt) (by simp) hk
  rw [checked] at hfail
  contradiction

theorem witness_cliqueNum : witness.cliqueNum ≤ 5 := by
  obtain ⟨S, hS⟩ := witness.exists_isNClique_cliqueNum
  rw [← hS.card_eq]
  apply Nat.le_of_lt_succ
  refine small_of_search cliqueStep 6 noSix S ?_
  intro x hx l hl
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨v, hv, rfl, hlt⟩ := hl y hy
  exact hS.isClique hx hv (ne_of_lt hlt)

theorem witness_triangles : EverySevenHasTriangle witness := by
  intro S hS
  by_contra h
  have hsmall : S.card < 7 := by
    refine small_of_search noTriangleStep 7 noSeven S ?_
    intro x hx l hl
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨v, hv, rfl, _⟩ := hl y hy
    by_cases hxv : edge x.val v.val = true
    · simp only [hxv, Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro z hz
      obtain ⟨w, hw, rfl, _⟩ := hl z hz
      by_cases hxw : edge x.val w.val = true
      · have hvw : edge v.val w.val ≠ true := by
          intro hvw
          exact h ⟨{x, v, w}, Finset.insert_subset hx
            (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)),
            is3Clique_triple_iff.mpr ⟨hxv, hxw, hvw⟩⟩
        simp [hvw]
      · simp [hxw]
    · simp [hxv]
  omega

/-- An explicit upper bound for the minimum clique number at order 22. -/
theorem h_22_le_five : Erdos813.h 22 ≤ 5 :=
  le_trans (Nat.sInf_le ⟨witness, witness_triangles, rfl⟩) witness_cliqueNum

end Finite813

/- Shared notation for the lower bound at 22 vertices. The weight w counts
both orientations of each edge in the common neighborhood. -/
noncomputable section
open Finset SimpleGraph Erdos813
open scoped Classical
namespace Order22

abbrev V := Fin 22
abbrev Graph := SimpleGraph V

structure Valid (F : Graph) : Prop where
  four : F.CliqueFree 4
  five : (Fᶜ).CliqueFree 5
  seven : EverySevenHasTriangle Fᶜ

def D (F : Graph) (v : V) : Finset V := univ.filter fun x => F.Adj v x
def X (F : Graph) (v : V) : Finset V := univ.filter fun x => x ≠ v ∧ ¬F.Adj v x
def S (F : Graph) (v x : V) : Finset V := D F v ∩ D F x
def arcs (F : Graph) (A : Finset V) : Finset (V × V) :=
  (A ×ˢ A).filter fun e => F.Adj e.1 e.2
def d (F : Graph) (v : V) : ℤ := (D F v).card
def m (F : Graph) (v : V) : ℤ := (X F v).card
def s (F : Graph) (v x : V) : ℤ := (S F v x).card
def w (F : Graph) (v x : V) : ℤ := (arcs F (S F v x)).card
def r (F : Graph) (v : V) : ℤ := d F v - 9
def p (F : Graph) (v : V) : ℤ := max (r F v) 0
def H (F : Graph) (v : V) : Finset V := (X F v).filter fun x => 0 < w F v x
def B (F : Graph) (v : V) : Finset V := (X F v).filter fun x => 8 ≤ w F v x
def T (F : Graph) (v : V) : Finset V := (X F v).filter fun x => 6 ≤ w F v x
def score (F : Graph) (v : V) : ℤ := ∑ x ∈ X F v, (w F v x + 4 * s F v x)

@[simp] lemma mem_D {F : Graph} {v x : V} : x ∈ D F v ↔ F.Adj v x := by simp [D]
@[simp] lemma mem_X {F : Graph} {v x : V} : x ∈ X F v ↔ x ≠ v ∧ ¬F.Adj v x := by simp [X]
@[simp] lemma mem_S {F : Graph} {v x y : V} :
    y ∈ S F v x ↔ F.Adj v y ∧ F.Adj x y := by simp [S]
@[simp] lemma mem_arcs {F : Graph} {A : Finset V} {a b : V} :
    (a,b) ∈ arcs F A ↔ (a ∈ A ∧ b ∈ A) ∧ F.Adj a b := by simp [arcs]
@[simp] lemma mem_H {F : Graph} {v x : V} :
    x ∈ H F v ↔ x ∈ X F v ∧ 0 < w F v x := mem_filter
@[simp] lemma mem_B {F : Graph} {v x : V} :
    x ∈ B F v ↔ x ∈ X F v ∧ 8 ≤ w F v x := mem_filter
@[simp] lemma mem_T {F : Graph} {v x : V} :
    x ∈ T F v ↔ x ∈ X F v ∧ 6 ≤ w F v x := mem_filter

end Order22
end

/-
Counting common neighbors of ordered nonedges, and oriented edges among them,
by summing first over oriented edges of the graph.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Order22

/- An edge has an independent common neighborhood, since an edge there
   would give four pairwise adjacent vertices. -/
lemma edge_common_indep {F : Graph} (hF : Valid F) {a b v x : V} (hab : F.Adj a b)
    (hv : v ∈ S F a b) (hx : x ∈ S F a b) : ¬ F.Adj v x := by
  intro hvx
  obtain ⟨hav, hbv⟩ := mem_S.mp hv
  obtain ⟨hax, hbx⟩ := mem_S.mp hx
  have ht : F.IsNClique 3 {a,b,v} := is3Clique_triple_iff.mpr ⟨hab,hav,hbv⟩
  apply hF.four (insert x {a,b,v})
  apply ht.insert
  intro u hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact hax.symm
  · exact hbx.symm
  · exact hvx.symm

lemma count_swap_adj (F : Graph) (g : V → ℤ) :
    (∑ v : V, ∑ u ∈ D F v, g u) = ∑ u : V, d F u * g u := by
  simp only [D, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  have eq : univ.filter (fun v => F.Adj v u) = D F u := by
    ext v
    simp [F.symm.iff]
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, d]

/- Partition the neighbors of u, for uv an edge, according to adjacency to v. -/
lemma count_adj_partition {F : Graph} {v u : V} (hu : u ∈ D F v) :
    ((X F v).filter (fun x => F.Adj x u)).card = (d F u - 1 - s F v u : ℤ) := by
  let A := (X F v).filter (fun x => F.Adj x u)
  have dis : Disjoint A (S F v u) := by
    rw [Finset.disjoint_left]
    intro x hx hs
    exact (mem_X.mp (mem_filter.mp hx).1).2 (mem_S.mp hs).1
  have eq : A ∪ S F v u = (D F u).erase v := by
    ext x
    simp only [A, mem_union, mem_filter, mem_X, mem_S, mem_erase, mem_D]
    have hne : F.Adj v x → x ≠ v := fun h => h.ne.symm
    have hsymm : F.Adj x u ↔ F.Adj u x := F.symm.iff _ _
    tauto
  have h := congrArg (fun t : Finset V => (t.card : ℤ)) eq
  have hv : v ∈ D F u := mem_D.mpr (mem_D.mp hu).symm
  simp only [card_union_of_disjoint dis, Nat.cast_add, cast_card_erase_of_mem hv] at h
  change (A.card : ℤ) = _
  unfold d s
  omega

lemma count_s (F : Graph) (v : V) :
    (∑ x ∈ X F v, s F v x) = ∑ u ∈ D F v, (d F u - 1 - s F v u) := by
  have expand (x : V) : s F v x = ∑ u ∈ D F v, if F.Adj x u then (1:ℤ) else 0 := by
    rw [sum_boole]
    have eq : S F v x = (D F v).filter (fun u => F.Adj x u) := by ext u; simp
    rw [s, eq]
  conv_lhs => simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl (fun u hu => ?_)
  rw [sum_boole, count_adj_partition hu]

lemma count_w_expand (F : Graph) (v x : V) :
    w F v x = ∑ e ∈ arcs F univ,
      if v ∈ S F e.1 e.2 ∧ x ∈ S F e.1 e.2 then (1:ℤ) else 0 := by
  rw [sum_boole]
  have eq : arcs F (S F v x) = (arcs F univ).filter
      (fun e => v ∈ S F e.1 e.2 ∧ x ∈ S F e.1 e.2) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_arcs, mem_univ, mem_S]
    have h₁ : F.Adj a v ↔ F.Adj v a := F.symm.iff _ _
    have h₂ : F.Adj a x ↔ F.Adj x a := F.symm.iff _ _
    have h₃ : F.Adj b v ↔ F.Adj v b := F.symm.iff _ _
    have h₄ : F.Adj b x ↔ F.Adj x b := F.symm.iff _ _
    tauto
  rw [w, eq]

lemma count_common_pairs {F : Graph} (hF : Valid F) {a b : V} (hab : F.Adj a b) :
    (∑ v : V, ∑ x ∈ X F v,
      if v ∈ S F a b ∧ x ∈ S F a b then (1:ℤ) else 0) =
        s F a b * (s F a b - 1) := by
  have inner (v : V) : (∑ x ∈ X F v,
      if v ∈ S F a b ∧ x ∈ S F a b then (1:ℤ) else 0) =
        if v ∈ S F a b then s F a b - 1 else 0 := by
    by_cases hv : v ∈ S F a b
    · have eq : (X F v).filter (fun x => x ∈ S F a b) = (S F a b).erase v := by
        ext x
        simp only [mem_filter, mem_X, mem_erase]
        exact ⟨fun h => ⟨h.1.1, h.2⟩,
          fun h => ⟨⟨h.1, edge_common_indep hF hab hv h.2⟩, h.2⟩⟩
      simp only [hv, true_and, if_true, sum_boole, eq, cast_card_erase_of_mem hv, s]
    · simp [hv]
  simp_rw [inner]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, s]

/- Count ordered nonedges and supporting arcs in the other order. -/
lemma count_w {F : Graph} (hF : Valid F) :
    (∑ v : V, ∑ x ∈ X F v, w F v x) =
      ∑ v : V, ∑ u ∈ D F v, s F v u * (s F v u - 1) := by
  calc
    _ = ∑ v : V, ∑ e ∈ arcs F univ, ∑ x ∈ X F v,
        if v ∈ S F e.1 e.2 ∧ x ∈ S F e.1 e.2 then (1:ℤ) else 0 := by
      refine sum_congr rfl (fun v _ => ?_)
      simp_rw [count_w_expand]
      rw [sum_comm]
    _ = ∑ e ∈ arcs F univ, s F e.1 e.2 * (s F e.1 e.2 - 1) := by
      rw [sum_comm]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hab
      exact count_common_pairs hF (mem_arcs.mp hab).2
    _ = _ := by simp only [arcs, sum_filter, sum_product, D]

theorem score_lower {F : Graph} (hF : Valid F) :
    (∑ v : V, 2 * d F v * (2 * d F v - 5)) ≤ ∑ v : V, score F v := by
  calc
    _ = ∑ u : V, d F u * (4 * d F u - 10) := by
      exact sum_congr rfl fun u _ => by ring
    _ = ∑ v : V, ∑ u ∈ D F v, (4 * d F u - 10) :=
      (count_swap_adj F (fun u => 4 * d F u - 10)).symm
    _ ≤ ∑ v : V, ∑ u ∈ D F v,
        (s F v u * (s F v u - 1) + 4 * (d F u - 1 - s F v u)) := by
      refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
      have h : s F v u ≤ 2 ∨ 3 ≤ s F v u := by omega
      rcases h with h | h
      · nlinarith [mul_nonneg (by omega : 0 ≤ 2 - s F v u) (by omega : 0 ≤ 3 - s F v u)]
      · nlinarith [mul_nonneg (by omega : 0 ≤ s F v u - 2) (by omega : 0 ≤ s F v u - 3)]
    _ = _ := by
      simp only [score, sum_add_distrib, ← mul_sum, count_s, count_w hF]

end Order22
end

/- The upper estimate for the double count at order 22. -/
noncomputable section
open Finset SimpleGraph Erdos813
open scoped Classical
namespace Order22

variable {F : Graph} {v x : V}

private lemma size_indep (hF : Valid F) (A : Finset V)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ¬F.Adj a b) : A.card ≤ 4 := by
  by_contra! h
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq (show 5 ≤ A.card by omega)
  exact hF.five t ⟨fun a ha' b hb' hne => ⟨hne, ha a (ht ha') b (ht hb')⟩, he⟩

private lemma size_light (hF : Valid F) (h0 : w F v x = 0) : s F v x ≤ 4 := by
  have he : arcs F (S F v x) = ∅ := card_eq_zero.mp (by unfold w at h0; omega)
  have := size_indep hF (S F v x) fun a ha b hb hab =>
    notMem_empty (a,b) (he ▸ mem_arcs.mpr ⟨⟨ha,hb⟩, hab⟩ : (a,b) ∈ (∅ : Finset (V × V)))
  unfold s
  omega

private lemma size_common (hF : Valid F) (hx : x ∈ X F v) :
    s F v x ≤ 4 + r F v + r F x := by
  obtain ⟨hxv,hno⟩ := mem_X.mp hx
  let U := D F v ∪ D F x
  let Y := (insert v (insert x U))ᶜ
  have small : Y.card ≤ 6 := by
    by_contra! h
    obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq (show 7 ≤ Y.card by omega)
    obtain ⟨t,ht,he⟩ := hF.seven Z hc
    have hadj (a : V) (ha : a ∈ t) : Fᶜ.Adj v a ∧ Fᶜ.Adj x a := by
      have hn := hZ (ht ha)
      simp only [Y,U,mem_compl,mem_insert,mem_union,mem_D,not_or] at hn
      exact ⟨⟨Ne.symm hn.1,hn.2.2.1⟩,⟨Ne.symm hn.2.1,hn.2.2.2⟩⟩
    have h4 := he.insert (a := x) (fun a ha => (hadj a ha).2)
    apply hF.five _ (h4.insert (a := v) ?_)
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨hxv.symm,hno⟩
    · exact (hadj a ha).1
  have hv : v ∉ insert x U := by
    simp [U, hxv.symm, show ¬ F.Adj x v from fun h => hno h.symm]
  have hx' : x ∉ U := by simp [U,hno]
  simp only [Y,card_compl,card_insert_of_notMem hv,card_insert_of_notMem hx',
    V,Fintype.card_fin] at small
  have := card_union_add_card_inter (D F v) (D F x)
  unfold U at small
  unfold s S r d
  omega

private lemma x_card (F : Graph) (v : V) : m F v = 12 - r F v := by
  have he : X F v = (insert v (D F v))ᶜ := by
    ext a
    simp
  unfold m r d
  have hv : v ∉ D F v := by simp
  rw [he, card_compl,card_insert_of_notMem hv]
  have hb := card_le_univ (insert v (D F v))
  rw [card_insert_of_notMem hv] at hb
  simp only [V, Fintype.card_fin] at hb ⊢
  omega

private lemma arcs_count (F : Graph) (A : Finset V) :
    (arcs F A).card = 2 * ((F.induce (A : Set V)).edgeFinset).card := by
  rw [two_mul_card_edgeFinset]
  symm
  refine card_bij (fun e _ => (e.1.val,e.2.val)) ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    exact mem_arcs.mpr ⟨⟨a.property,b.property⟩,(mem_filter.mp hab).2⟩
  · rintro ⟨a,b⟩ _ ⟨c,u⟩ _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)
  · rintro ⟨a,b⟩ hab
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_arcs.mp hab
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

private lemma weight_props (hF : Valid F) (hx : x ∈ X F v) :
    (∃ k : ℤ, w F v x = 2 * k) ∧ w F v x ≤ 8 + 6 * (p F v + p F x) := by
  let A := S F v x
  let J := F.induce (A : Set V)
  have ht : J.CliqueFree (2+1) := by
    apply (cliqueFree_induce_iff F (A : Set V) _).mpr
    intro t hsub hc
    exact hF.four _ (hc.insert (a := v) (fun a ha => (mem_S.mp (hsub ha)).1))
  have hcard : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
  have hw : w F v x = 2 * (J.edgeFinset.card : ℤ) := by
    unfold w
    rw [arcs_count]
    push_cast
    rfl
  refine ⟨⟨_,hw⟩, ?_⟩
  have hdeg (a : (A : Set V)) : J.degree a ≤ 4 := by
    let f : (A : Set V) ↪ V := Function.Embedding.subtype _
    rw [← card_neighborFinset_eq_degree, ← card_map (f := f)]
    apply size_indep hF
    intro b hb c hc he
    obtain ⟨b,hb1,rfl⟩ := mem_map.mp hb
    obtain ⟨c,hc1,rfl⟩ := mem_map.mp hc
    exact ht _ (is3Clique_triple_iff.mpr
      ⟨(J.mem_neighborFinset a b).mp hb1,(J.mem_neighborFinset a c).mp hc1,he⟩)
  have hb : 2 * J.edgeFinset.card ≤ 4 * A.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _a : (A : Set V), (4 : ℕ) := sum_le_sum fun a _ => hdeg a
      _ = _ := by simp [mul_comm]
  have hs : (A.card : ℤ) ≤ 4 + p F v + p F x :=
    (size_common hF hx).trans (by unfold p; omega)
  have hp : 0 ≤ p F v + p F x := by unfold p; omega
  rw [hw]
  by_cases ha : 8 ≤ A.card
  · omega
  have hm := ht.card_edgeFinset_le
  dsimp only at hm
  rw [hcard] at hm
  interval_cases A.card <;> norm_num [Nat.choose] at hm <;> omega

private def charge (F : Graph) (v x : V) : ℤ :=
  8 + 2 * r F v + (if 0 < w F v x then 2 + 2 * r F v else 0)
    + (if 6 ≤ w F v x then 1 else 0) + (if 8 ≤ w F v x then 1 + 6 * p F v else 0)

private lemma charge_pair (hF : Valid F) (hx : x ∈ X F v) :
    w F v x + 4 * s F v x ≤ charge F v x + charge F x v := by
  obtain ⟨⟨k,hk⟩,hub⟩ := weight_props hF hx
  have hc := size_common hF hx
  have hsym : w F x v = w F v x := by unfold w S; rw [inter_comm]
  have hn : 0 ≤ w F v x := by unfold w; omega
  unfold charge
  rw [hsym]
  by_cases h0 : w F v x = 0
  · have hl := size_light hF h0
    simp only [h0]
    omega
  split_ifs <;> omega

private lemma charge_sum (F : Graph) (v : V) :
    ∑ x ∈ X F v, charge F v x =
      (8 + 2 * r F v) * m F v + (2 + 2 * r F v) * (H F v).card +
      (T F v).card + (1 + 6 * p F v) * (B F v).card := by
  simp only [charge, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, m,H,T,B]
  ring

private lemma strict_numeric (r a b c : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : b ≤ c)
    (h3 : c ≤ 3) (h24 : 3 * a + 5 * b ≤ 24) :
    (8 + 2 * r) * (12 - r) + (2 + 2 * r) * a + c + (1 + 6 * max r 0) * b <
      (9+r) * (2*(9+r)-5) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right hr.le]
    have hgap : 0 < 4*r^2 + 15*r + 15 := by nlinarith [sq_nonneg (8*r+15)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 2 + 2*r ≤ 0 by omega) ha]
  · norm_num
    omega
  · rw [max_eq_left hr.le]
    have hgap : 0 < 4*r^2 - 9*r + 9 := by nlinarith [sq_nonneg (8*r-9)]
    have hbound : (2 + 2*r)*a + (1+6*r)*b ≤ 9 + 24*r := by
      nlinarith [mul_le_mul_of_nonneg_left h24 (show 0 ≤ 2+2*r by omega),
        mul_le_mul_of_nonneg_left (hcb.trans h3) (show 0 ≤ 8*r-7 by omega)]
    nlinarith

theorem score_upper {F : Graph} (hF : Valid F)
    (bounds : ∀ v, (T F v).card ≤ 3 ∧ 3 * (H F v).card + 5 * (B F v).card ≤ 24) :
    (∑ v : V, score F v) < ∑ v : V, 2 * d F v * (2 * d F v - 5) := by
  have hswap : (∑ v : V, ∑ x ∈ X F v, charge F x v) =
      ∑ v : V, ∑ x ∈ X F v, charge F v x := by
    unfold X
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro x _
    simp only [show (v ≠ x) ↔ (x ≠ v) from ne_comm, F.symm.iff v x]
  calc
    _ ≤ ∑ v : V, ∑ x ∈ X F v, (charge F v x + charge F x v) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ hx => charge_pair hF hx
    _ = ∑ v : V, 2 * (∑ x ∈ X F v, charge F v x) := by
      simp only [sum_add_distrib, hswap, two_mul]
    _ < _ := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro v _
      obtain ⟨ht,hh⟩ := bounds v
      have hb : B F v ⊆ T F v := by
        intro x hx
        obtain ⟨hx,hw⟩ := mem_B.mp hx
        exact mem_T.mpr ⟨hx, by omega⟩
      have hbt := card_le_card hb
      have h := strict_numeric (r F v) ((H F v).card : ℤ) ((B F v).card : ℤ)
        ((T F v).card : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [charge_sum,x_card]
      unfold p r at *
      nlinarith

end Order22
end

/-
# Adjacent heavy vertices

An edge in the common neighborhood of v and x supports x at v. If x and y
are adjacent, their supporting edges must intersect. Otherwise these two
edges, v, x and y would form a seven-set with no independent triple.
-/

noncomputable section
open Finset SimpleGraph Erdos813
open scoped Classical
namespace Order22

variable {F : Graph} {v x y z a b c e : V}

private lemma no_four (hF : Valid F) (hxy : F.Adj x y) (hxz : F.Adj x z)
    (hxa : F.Adj x a) (hyz : F.Adj y z) (hya : F.Adj y a) (hza : F.Adj z a) :
    False := by
  have ht : F.IsNClique 3 {y,z,a} := is3Clique_triple_iff.mpr ⟨hyz, hya, hza⟩
  exact hF.four {x,y,z,a} (ht.insert (by simp [hxy, hxz, hxa]))

private lemma one_in_clique {t A : Finset V} (ht : (Fᶜ).IsNClique 3 t)
    (hA : F.IsNClique 3 A) : (t ∩ A).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hit, hiA⟩ := mem_inter.mp hi
  obtain ⟨hjt, hjA⟩ := mem_inter.mp hj
  by_contra hne
  exact (ht.isClique hit hjt hne).2 (hA.isClique hiA hjA hne)

private lemma support_meets (hF : Valid F) (hx : x ∈ X F v) (hy : y ∈ X F v)
    (he : F.Adj x y) (hab : (a,b) ∈ arcs F (S F v x))
    (hce : (c,e) ∈ arcs F (S F v y)) :
    a = c ∨ a = e ∨ b = c ∨ b = e := by
  obtain ⟨hxv, hvx⟩ := mem_X.mp hx
  obtain ⟨hyv, hvy⟩ := mem_X.mp hy
  obtain ⟨⟨ha, hb⟩, hab'⟩ := mem_arcs.mp hab
  obtain ⟨⟨hc, hd⟩, hce'⟩ := mem_arcs.mp hce
  obtain ⟨hva, hxa⟩ := mem_S.mp ha
  obtain ⟨hvb, hxb⟩ := mem_S.mp hb
  obtain ⟨hvc, hyc⟩ := mem_S.mp hc
  obtain ⟨hve, hye⟩ := mem_S.mp hd
  by_contra! h
  obtain ⟨hac, hae, hbc, hbe⟩ := h
  have hxc : x ≠ c := fun h => hvx (h.symm ▸ hvc)
  have hxe : x ≠ e := fun h => hvx (h.symm ▸ hve)
  have hya : y ≠ a := fun h => hvy (h.symm ▸ hva)
  have hyb : y ≠ b := fun h => hvy (h.symm ▸ hvb)
  have h7 : ({v,x,y,a,b,c,e} : Finset V).card = 7 := by
    simp [card_insert_of_notMem, hxv.symm, hyv.symm, hva.ne, hvb.ne, hvc.ne, hve.ne,
      he.ne, hxa.ne, hxb.ne, hxc, hxe, hya, hyb, hyc.ne, hye.ne, hab'.ne,
      hac, hae, hbc, hbe, hce'.ne]
  obtain ⟨t, hsub, ht⟩ := hF.seven _ h7
  by_cases hv : v ∈ t
  · have ht' : t ⊆ {v,x,y} := by
      intro i hi
      have hni : ¬F.Adj v i := fun h => (ht.isClique hv hi h.ne).2 h
      have hm := hsub hi
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact (hni hva).elim
      · exact (hni hvb).elim
      · exact (hni hvc).elim
      · exact (hni hve).elim
    have hteq : t = {v,x,y} :=
      eq_of_subset_of_card_le ht' (by simp [ht.card_eq, hxv.symm, hyv.symm, he.ne])
    rw [hteq] at ht
    exact (ht.isClique (by simp : x ∈ ({v,x,y} : Finset V)) (by simp) he.ne).2 he
  · have ht' : t ⊆ (t ∩ {x,a,b}) ∪ (t ∩ {y,c,e}) := by
      intro i hi
      have hm := hsub hi
      have hne : i ≠ v := fun h => hv (h ▸ hi)
      simp only [mem_insert, mem_singleton, hne, false_or] at hm
      simp only [mem_union, mem_inter, hi, true_and, mem_insert, mem_singleton]
      rcases hm with h | h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have hA : F.IsNClique 3 {x,a,b} := is3Clique_triple_iff.mpr ⟨hxa, hxb, hab'⟩
    have hB : F.IsNClique 3 {y,c,e} := is3Clique_triple_iff.mpr ⟨hyc, hye, hce'⟩
    have hcard := (card_le_card ht').trans (card_union_le _ _)
    have h₁ := one_in_clique ht hA
    have h₂ := one_in_clique ht hB
    have h₃ := ht.card_eq
    omega

private lemma arc_flip {A : Finset V} (h : (a,b) ∈ arcs F A) : (b,a) ∈ arcs F A := by
  obtain ⟨⟨ha,hb⟩, he⟩ := mem_arcs.mp h
  exact mem_arcs.mpr ⟨⟨hb,ha⟩, he.symm⟩

private lemma get_support (hx : x ∈ H F v) : ∃ a b, (a,b) ∈ arcs F (S F v x) := by
  have hpos := (mem_H.mp hx).2
  unfold w at hpos
  obtain ⟨⟨a,b⟩, hab⟩ := card_pos.mp (show 0 < (arcs F (S F v x)).card by omega)
  exact ⟨a,b,hab⟩

private lemma shared_center (hF : Valid F) (hx : x ∈ H F v) (hy : y ∈ H F v)
    (he : F.Adj x y) : ∃ a b c, (a,b) ∈ arcs F (S F v x) ∧
    (a,c) ∈ arcs F (S F v y) := by
  obtain ⟨a,b,hab⟩ := get_support hx
  obtain ⟨c,e,hce⟩ := get_support hy
  rcases support_meets hF (mem_H.mp hx).1 (mem_H.mp hy).1 he hab hce with
    rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,hab,hce⟩
  · exact ⟨_,_,_,hab,arc_flip hce⟩
  · exact ⟨_,_,_,arc_flip hab,hce⟩
  · exact ⟨_,_,_,arc_flip hab,arc_flip hce⟩

/-- A third support cannot avoid the common center. Its endpoints would have
to be the other two ends of the first two edges, creating a four-clique. -/
theorem heavy_triangle {F : Graph} (hF : Valid F) {v x y z : V}
    (hx : x ∈ H F v) (hy : y ∈ H F v) (hz : z ∈ H F v)
    (hxy : F.Adj x y) (hxz : F.Adj x z) (hyz : F.Adj y z) : False := by
  obtain ⟨a,b,c,hab,hac⟩ := shared_center hF hx hy hxy
  obtain ⟨i,j,hij⟩ := get_support hz
  have hm₁ := support_meets hF (mem_H.mp hx).1 (mem_H.mp hz).1 hxz hab hij
  have hm₂ := support_meets hF (mem_H.mp hy).1 (mem_H.mp hz).1 hyz hac hij
  obtain ⟨⟨ha, hb⟩, hab'⟩ := mem_arcs.mp hab
  obtain ⟨⟨ha', hc⟩, hac'⟩ := mem_arcs.mp hac
  obtain ⟨⟨hi, hj⟩, hij'⟩ := mem_arcs.mp hij
  obtain ⟨hva,hxa⟩ := mem_S.mp ha
  obtain ⟨hvb,hxb⟩ := mem_S.mp hb
  obtain ⟨hvc,hyc⟩ := mem_S.mp hc
  have hya := (mem_S.mp ha').2
  have hza : ¬F.Adj z a := fun he => no_four hF hxy hxz hxa hyz hya he
  have hai : a ≠ i := fun h => hza (h.symm ▸ (mem_S.mp hi).2)
  have haj : a ≠ j := fun h => hza (h.symm ▸ (mem_S.mp hj).2)
  have hbc : b ≠ c := fun h => no_four hF hxy hxa hxb hya (h.symm ▸ hyc) hab'
  simp only [hai, haj, false_or] at hm₁ hm₂
  apply no_four hF hva hvb hvc hab' hac'
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with h | h
  · exact (hbc h.symm).elim
  · exact h.symm ▸ hij'
  · exact h.symm ▸ hij'.symm
  · exact (hbc h.symm).elim

/-- An adjacent pair has an independent common neighborhood. -/
private lemma common_card (hF : Valid F) (hva : F.Adj v a) :
    (S F v a).card ≤ 4 := by
  by_contra! h
  apply hF.five.mono (show 5 ≤ (S F v a).card from h) (S F v a)
  refine ⟨?_,rfl⟩
  intro i hi j hj hne
  obtain ⟨hvi,hai⟩ := mem_S.mp hi
  obtain ⟨hvj,haj⟩ := mem_S.mp hj
  exact ⟨hne, fun hij => no_four hF hva hvi hvj hai haj hij⟩

/-- All supports at x meet the chosen edge at y. Its other endpoint c
cannot be adjacent to x, since x, y, a and c would form a four-clique. -/
private lemma in_star (hF : Valid F) (hx : x ∈ H F v) (hy : y ∈ H F v)
    (he : F.Adj x y) (hxa : F.Adj x a) (hac : (a,c) ∈ arcs F (S F v y)) :
    arcs F (S F v x) ⊆ ({a} ×ˢ S F v a) ∪ (S F v a ×ˢ {a}) := by
  rintro ⟨i,j⟩ hij
  have hm := support_meets hF (mem_H.mp hx).1 (mem_H.mp hy).1 he hij hac
  obtain ⟨⟨ha,hc⟩,hac'⟩ := mem_arcs.mp hac
  obtain ⟨⟨hi,hj⟩,hij'⟩ := mem_arcs.mp hij
  have hxc : ¬F.Adj x c := fun h =>
    no_four hF he hxa h (mem_S.mp ha).2 (mem_S.mp hc).2 hac'
  rcases hm with rfl | rfl | rfl | rfl
  · exact mem_union.mpr (.inl (mem_product.mpr
      ⟨mem_singleton_self _, mem_S.mpr ⟨(mem_S.mp hj).1, hij'⟩⟩))
  · exact (hxc (mem_S.mp hi).2).elim
  · exact mem_union.mpr (.inr (mem_product.mpr
      ⟨mem_S.mpr ⟨(mem_S.mp hi).1, hij'.symm⟩, mem_singleton_self _⟩))
  · exact (hxc (mem_S.mp hj).2).elim

/-- Supports at adjacent heavy vertices have a common center and disjoint
sets of leaves. There are at most four leaves, each counted in both directions. -/
theorem heavy_adj {F : Graph} (hF : Valid F) {v x y : V} (hx : x ∈ H F v)
    (hy : y ∈ H F v) (he : F.Adj x y) : w F v x + w F v y ≤ 8 := by
  obtain ⟨a,b,c,hab,hac⟩ := shared_center hF hx hy he
  obtain ⟨hva,hxa⟩ := mem_S.mp (mem_arcs.mp hab).1.1
  have hya := (mem_S.mp (mem_arcs.mp hac).1.1).2
  have hdis : Disjoint (arcs F (S F v x)) (arcs F (S F v y)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    obtain ⟨⟨hxi,hxj⟩,hij⟩ := mem_arcs.mp hi
    obtain ⟨⟨hyi,hyj⟩,_⟩ := mem_arcs.mp hj
    exact no_four hF he (mem_S.mp hxi).2 (mem_S.mp hxj).2
      (mem_S.mp hyi).2 (mem_S.mp hyj).2 hij
  have hsub := union_subset (in_star hF hx hy he hxa hac) (in_star hF hy hx he.symm hya hab)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdis] at hcard
  simp only [card_product, card_singleton, one_mul, mul_one] at hcard
  have hle := common_card hF hva
  unfold w
  omega


end Order22
end

/-
Small Ramsey estimates for the 22-vertex lower bound. We use the usual
neighborhood recursion and exclude the 3-regular graph on nine vertices
by the handshaking lemma.
-/

noncomputable section
open Finset SimpleGraph Erdos813
open scoped Classical
namespace Order22

private def NoTriangle (F : Graph) (A : Finset V) : Prop :=
  ∀ ⦃x y z : V⦄, x ∈ A → y ∈ A → z ∈ A → F.Adj x y → F.Adj x z → F.Adj y z → False

private def Cap (F : Graph) (A : Finset V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s ⊆ A → (Fᶜ).IsClique s → s.card ≤ k

private def near (F : Graph) (A : Finset V) (x : V) := A.filter (F.Adj x)

private lemma mem_near {F : Graph} {A : Finset V} {x y : V} :
    y ∈ near F A x ↔ y ∈ A ∧ F.Adj x y := mem_filter

private lemma near_subset (F : Graph) (A : Finset V) (x : V) : near F A x ⊆ A :=
  filter_subset _ _

private lemma partition_at {F : Graph} {A : Finset V} {k : ℕ} {x : V} (hx : x ∈ A)
    (ht : NoTriangle F A) (hc : Cap F A (k + 1)) :
    A.card = (near F A x).card + (near Fᶜ A x).card + 1 ∧
    (near F A x).card ≤ k + 1 ∧ NoTriangle F (near Fᶜ A x) ∧ Cap F (near Fᶜ A x) k := by
  have hs : near F A x ⊆ A := near_subset _ _ _
  have hr : near Fᶜ A x ⊆ A := near_subset _ _ _
  refine ⟨?_, hc _ hs ?_, fun _ _ _ ha hb he => ht (hr ha) (hr hb) (hr he), ?_⟩
  · have hd : Disjoint (near F A x) (near Fᶜ A x) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_near.mp hb).2.2 (mem_near.mp ha).2
    have he : near F A x ∪ near Fᶜ A x = A.erase x := by
      ext y
      simp only [mem_union, mem_near, compl_adj, mem_erase]
      by_cases h : x = y
      · subst y
        simp
      · have hy := Ne.symm h
        tauto
    rw [← card_union_of_disjoint hd, he, card_erase_add_one hx]
  · intro a ha b hb hab
    exact ⟨hab, ht hx (hs ha) (hs hb) (mem_near.mp ha).2 (mem_near.mp hb).2⟩
  · intro s hsub hcl
    have hne : x ∉ s := fun h => (mem_near.mp (hsub h)).2.ne rfl
    have hcc : (Fᶜ).IsClique (insert x s : Finset V) := by
      rw [coe_insert, isClique_insert]
      exact ⟨hcl, fun y hy _ => (mem_near.mp (hsub hy)).2⟩
    have hcard := hc _ (insert_subset hx (Subset.trans hsub hr)) hcc
    rw [card_insert_of_notMem hne] at hcard
    omega

private lemma cap_zero {F : Graph} {A : Finset V} (hc : Cap F A 0) : A.card ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := card_pos.mp h
  have := hc {x} (singleton_subset_iff.mpr hx) (by simp)
  simp at this

private lemma ramsey_step {F : Graph} {A : Finset V} {k b : ℕ}
    (step : ∀ s : Finset V, NoTriangle F s → Cap F s k → s.card ≤ b)
    (ht : NoTriangle F A) (hc : Cap F A (k + 1)) : A.card ≤ (k + 1) + b + 1 := by
  by_cases h : A.Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨he, ha, hb, hd⟩ := partition_at hx ht hc
    have := step _ hb hd
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma cap_one {F : Graph} {A : Finset V} (ht : NoTriangle F A) (hc : Cap F A 1) :
    A.card ≤ 2 :=
  ramsey_step (k := 0) (b := 0) (fun _ _ h => cap_zero h) ht hc

private lemma cap_two {F : Graph} {A : Finset V} (ht : NoTriangle F A) (hc : Cap F A 2) :
    A.card ≤ 5 :=
  ramsey_step (k := 1) (b := 2) (fun _ => cap_one) ht hc

private lemma cap_three {F : Graph} {A : Finset V} (ht : NoTriangle F A) (hc : Cap F A 3) :
    A.card ≤ 8 := by
  by_contra! h
  have h9 : A.card = 9 := by
    have := ramsey_step (k := 2) (b := 5) (fun _ => cap_two) ht hc
    omega
  let G := F.induce (A : Set V)
  have hdeg (x : (A : Set V)) : G.degree x = 3 := by
    obtain ⟨he, ha, hb, hd⟩ := partition_at (x := x.val) x.property ht hc
    have := cap_two hb hd
    have heq : (G.neighborFinset x).map (.subtype (· ∈ (A : Set V))) = near F A x.val := by
      ext y
      simp [G, near, and_comm]
    rw [← card_neighborFinset_eq_degree, ← card_map (.subtype (· ∈ (A : Set V))), heq]
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsize : Fintype.card (A : Set V) = 9 := by simpa using h9
  simp only [hdeg, sum_const, card_univ, hsize, smul_eq_mul] at hsum
  omega

private lemma cap_four {F : Graph} {A : Finset V} (ht : NoTriangle F A) (hc : Cap F A 4) :
    A.card ≤ 13 :=
  ramsey_step (k := 3) (b := 8) (fun _ => cap_three) ht hc

private lemma cap_of_free {F : Graph} {k : ℕ}
    (hc : (Fᶜ).CliqueFree (k + 1)) (A : Finset V) : Cap F A k := by
  intro s _ hcl
  by_contra! hn
  obtain ⟨u, hu, he⟩ := exists_subset_card_eq (show k+1 ≤ s.card from hn)
  exact hc u ⟨hcl.subset hu, he⟩

private lemma cap_X {F : Graph} (hf : (Fᶜ).CliqueFree 5) (v : V) :
    Cap F (X F v) 3 := by
  intro s hs hcl
  have hne : v ∉ s := fun h => (mem_X.mp (hs h)).1 rfl
  have hcc : (Fᶜ).IsClique (insert v s : Finset V) := by
    rw [coe_insert, isClique_insert]
    exact ⟨hcl, fun y hy hne' => ⟨hne', (mem_X.mp (hs hy)).2⟩⟩
  have hcard := cap_of_free (k := 4) hf _ _ (Subset.refl _) hcc
  rw [card_insert_of_notMem hne] at hcard
  omega

/-- A four-clique of F would leave eighteen vertices with no triangle
in F. Otherwise its union with a disjoint triangle would contradict h7. -/
theorem four_free {F : Graph} (h5 : (Fᶜ).CliqueFree 5)
    (h7 : EverySevenHasTriangle Fᶜ) : F.CliqueFree 4 := by
  intro A hA
  have ht : NoTriangle F Aᶜ := by
    intro x y z hx hy hz hxy hxz hyz
    let U : Finset V := {x, y, z}
    have hu : F.IsNClique 3 U := is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
    have hsub : U ⊆ Aᶜ :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have hd : Disjoint A U := disjoint_left.mpr fun _ ha hb => mem_compl.mp (hsub hb) ha
    obtain ⟨s, hs, htri⟩ := h7 (A ∪ U) (by
      rw [card_union_of_disjoint hd, hA.card_eq, hu.card_eq])
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp htri
    have ha := mem_union.mp (hs (show a ∈ ({a, b, c} : Finset V) by simp))
    have hb := mem_union.mp (hs (show b ∈ ({a, b, c} : Finset V) by simp))
    have hc := mem_union.mp (hs (show c ∈ ({a, b, c} : Finset V) by simp))
    have diff {i j : V} (h : Fᶜ.Adj i j) :
        ¬(i ∈ A ∧ j ∈ A) ∧ ¬(i ∈ U ∧ j ∈ U) :=
      ⟨fun h' => h.2 (hA.isClique h'.1 h'.2 h.ne),
        fun h' => h.2 (hu.isClique h'.1 h'.2 h.ne)⟩
    have ab := diff hab
    have ac := diff hac
    have bc := diff hbc
    rcases ha with ha | ha
    · exact bc.2 ⟨hb.resolve_left (fun h => ab.1 ⟨ha, h⟩),
          hc.resolve_left (fun h => ac.1 ⟨ha, h⟩)⟩
    · exact bc.1 ⟨hb.resolve_right (fun h => ab.2 ⟨ha, h⟩),
          hc.resolve_right (fun h => ac.2 ⟨ha, h⟩)⟩
  have hc := cap_four ht (cap_of_free h5 _)
  rw [card_compl, hA.card_eq] at hc
  norm_num [V] at hc

/-- The high-weight vertices are independent. Vertices of weight at least
eight are isolated even in the full positive-weight graph, so we can add
all of them to any independent set in the remainder. -/
theorem heavy_sizes {F : Graph} (hF : Valid F) (v : V)
    (ha : ∀ {x y : V}, x ∈ H F v → y ∈ H F v → F.Adj x y →
      w F v x + w F v y ≤ 8)
    (ht : ∀ {x y z : V}, x ∈ H F v → y ∈ H F v → z ∈ H F v →
      F.Adj x y → F.Adj x z → F.Adj y z → False) :
    (T F v).card ≤ 3 ∧ 3 * (H F v).card + 5 * (B F v).card ≤ 24 := by
  have hB : B F v ⊆ H F v := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_B.mp hx
    exact mem_H.mpr ⟨h1, by omega⟩
  have hT : T F v ⊆ H F v := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_T.mp hx
    exact mem_H.mpr ⟨h1, by omega⟩
  have hX : H F v ⊆ X F v := fun _ hx => (mem_H.mp hx).1
  have hcap := cap_X hF.five v
  have hsmall : (T F v).card ≤ 3 := by
    apply hcap _ (Subset.trans hT hX)
    intro x hx y hy hne
    refine ⟨hne, fun h => ?_⟩
    have hsum := ha (hT hx) (hT hy) h
    have hw := (mem_T.mp hx).2
    have hw' := (mem_T.mp hy).2
    omega
  refine ⟨hsmall, ?_⟩
  have hbt : B F v ⊆ T F v := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_B.mp hx
    exact mem_T.mpr ⟨h1, by omega⟩
  have hb3 := (card_le_card hbt).trans hsmall
  let U := H F v \ B F v
  have hu : U ⊆ H F v := sdiff_subset
  have htu : NoTriangle F U := fun _ _ _ hx hy hz => ht (hu hx) (hu hy) (hu hz)
  have hiso {x y : V} (hx : x ∈ B F v) (hy : y ∈ H F v) : ¬ F.Adj x y := by
    intro hxy
    have hsum := ha (hB hx) hy hxy
    have hw := (mem_B.mp hx).2
    have hw' := (mem_H.mp hy).2
    omega
  have hcu : Cap F U (3 - (B F v).card) := by
    intro s hs hcl
    have hs' := Subset.trans hs hu
    have hsub : s ∪ B F v ⊆ X F v := Subset.trans (union_subset hs' hB) hX
    have hcl' : (Fᶜ).IsClique (s ∪ B F v : Finset V) := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hcl hx hy hne
      · exact ⟨hne, fun h => hiso hy (hs' hx) h.symm⟩
      · exact ⟨hne, hiso hx (hs' hy)⟩
      · exact ⟨hne, hiso hx (hB hy)⟩
    have hd : Disjoint s (B F v) :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hs hx)).2
    have hsize := hcap _ hsub hcl'
    rw [card_union_of_disjoint hd] at hsize
    omega
  have hsize : U.card = (H F v).card - (B F v).card := card_sdiff_of_subset hB
  interval_cases he : (B F v).card
  · have := cap_three htu (by simpa [he] using hcu)
    omega
  · have := cap_two htu (by simpa [he] using hcu)
    omega
  · have := cap_one htu (by simpa [he] using hcu)
    omega
  · have := cap_zero (F := F) (A := U) (by simpa [he] using hcu)
    omega

end Order22
end

/- Combining the two estimates rules out a graph with clique number at most four. -/
namespace Order22
open Finset SimpleGraph Erdos813

theorem no_counterexample {F : Graph} (hF : Valid F) : False := by
  refine (not_lt_of_ge (score_lower hF)) (score_upper hF ?_)
  intro v
  exact heavy_sizes hF v (fun hx hy he => heavy_adj hF hx hy he)
    (fun hx hy hz hxy hxz hyz => heavy_triangle hF hx hy hz hxy hxz hyz)

theorem contains_five (G : Graph) (hg : EverySevenHasTriangle G) :
    ∃ t, G.IsNClique 5 t := by
  by_contra! h
  have h5 : ((Gᶜ)ᶜ).CliqueFree 5 := by rw [compl_compl]; exact h
  have h7 : EverySevenHasTriangle ((Gᶜ)ᶜ) := by simpa using hg
  exact no_counterexample (F := Gᶜ) ⟨four_free h5 h7,h5,h7⟩

theorem h22_lower : 5 ≤ Erdos813.h 22 := by
  unfold Erdos813.h
  refine le_csInf ⟨_, ⊤, everySevenHasTriangle_top 22, rfl⟩ ?_
  rintro _ ⟨G, hg, rfl⟩
  obtain ⟨t,ht⟩ := contains_five G hg
  exact ht.card_eq ▸ ht.isClique.card_le_cliqueNum

/-- The exact value at 22, with no hypothesis on any other order. -/
theorem h22_exact : Erdos813.h 22 = 5 :=
  le_antisymm Finite813.h_22_le_five h22_lower

#print axioms contains_five
#print axioms h22_exact
end Order22
