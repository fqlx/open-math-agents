import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Counterexample to the H3 statement in open-math-agents PR 14987

The definition `H3` below is copied verbatim from the proposed reduction's H3.
The counterexample has m = 100, d = 1. The first 90 vertices form a clique A,
the next 90 vertices form an independent set Q, and the next 20 form D = D₀.
Every vertex of D is joined to A ∪ Q. Every vertex of Q is joined to the first
30 vertices of A. The remaining 200 vertices are isolated.

Any copy of C200 would use all 200 non-isolated vertices. Its successor map
would inject the 90 vertices of Q into their 50-element neighborhood.
-/

open SimpleGraph Finset

namespace EC3H3Counterexample

/-- Verbatim H3 from PR 14987 (the namespace alone has changed). -/
def H3 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A Q D₀ D : Finset (Fin (4 * m))),
    2 ≤ m → 1 ≤ d → 100 * d ≤ m →
    Disjoint A Q → Disjoint A D → Disjoint Q D → D₀ ⊆ D →
    D.card ≤ D₀.card + 10 * d →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) →
    9 * m ≤ 10 * A.card →
    2 * m ≤ A.card + Q.card + D.card →
    m + 10 * d ≤ A.card + Q.card →
    m + 10 * d ≤ A.card + D₀.card →
    (∀ q ∈ Q, A.card ≤ 3 * (A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬ G.Adj q y)).card ≤ d) →
    (∀ x ∈ D₀, (Q.filter (fun y => ¬ G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬ G.Adj x y)).card ≤ d) →
    (∀ x ∈ D, A.card ≤ 4 * (A.filter (G.Adj x)).card) →
    cycleGraph (2 * m) ⊑ G

def A : Finset (Fin 400) := univ.filter fun x => x.val < 90
def A₀ : Finset (Fin 400) := univ.filter fun x => x.val < 30
def Q : Finset (Fin 400) := univ.filter fun x => 90 ≤ x.val ∧ x.val < 180
def D : Finset (Fin 400) := univ.filter fun x => 180 ≤ x.val ∧ x.val < 200
def NQ : Finset (Fin 400) := univ.filter fun x => x.val < 30 ∨ 180 ≤ x.val ∧ x.val < 200

def halfAdj (x y : Fin 400) : Prop :=
  (x.val < 90 ∧ y.val < 90) ∨
  (180 ≤ x.val ∧ x.val < 200 ∧ y.val < 180) ∨
  (90 ≤ x.val ∧ x.val < 180 ∧ y.val < 30)

def graph : SimpleGraph (Fin 400) where
  Adj x y := x.val ≠ y.val ∧ (halfAdj x y ∨ halfAdj y x)
  symm := ⟨by intro x y h; exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨by intro x; simp⟩

instance : DecidableRel graph.Adj := fun x y => by
  dsimp only [graph, halfAdj]
  infer_instance

set_option maxRecDepth 10000 in
lemma card_A : A.card = 90 := by decide
set_option maxRecDepth 10000 in
lemma card_A₀ : A₀.card = 30 := by decide
set_option maxRecDepth 10000 in
lemma card_Q : Q.card = 90 := by decide
set_option maxRecDepth 10000 in
lemma card_D : D.card = 20 := by decide
set_option maxRecDepth 10000 in
lemma card_NQ : NQ.card = 50 := by decide

@[simp] lemma mem_A (x : Fin 400) : x ∈ A ↔ x.val < 90 := by simp [A]
@[simp] lemma mem_A₀ (x : Fin 400) : x ∈ A₀ ↔ x.val < 30 := by simp [A₀]
@[simp] lemma mem_Q (x : Fin 400) : x ∈ Q ↔ 90 ≤ x.val ∧ x.val < 180 := by simp [Q]
@[simp] lemma mem_D (x : Fin 400) : x ∈ D ↔ 180 ≤ x.val ∧ x.val < 200 := by simp [D]
@[simp] lemma mem_NQ (x : Fin 400) : x ∈ NQ ↔ x.val < 30 ∨ 180 ≤ x.val ∧ x.val < 200 := by simp [NQ]

lemma adj_iff (x y : Fin 400) : graph.Adj x y ↔
    x.val ≠ y.val ∧ (halfAdj x y ∨ halfAdj y x) := Iff.rfl

lemma adj_active {x y : Fin 400} (h : graph.Adj x y) : x.val < 200 := by
  rw [adj_iff] at h
  dsimp only [halfAdj] at h
  omega

lemma adj_Q {x y : Fin 400} (hx : x ∈ Q) (h : graph.Adj x y) : y ∈ NQ := by
  rw [mem_Q] at hx
  rw [adj_iff] at h
  rw [mem_NQ]
  dsimp only [halfAdj] at h
  omega

lemma A_disjoint_Q : Disjoint A Q := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [mem_A, mem_Q] at hx hy
  omega

lemma A_disjoint_D : Disjoint A D := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [mem_A, mem_D] at hx hy
  omega

lemma Q_disjoint_D : Disjoint Q D := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [mem_Q, mem_D] at hx hy
  omega

lemma clique_A : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → graph.Adj x y := by
  intro x hx y hy hxy
  simp only [mem_A] at hx hy
  rw [adj_iff]
  exact ⟨fun h => hxy (Fin.ext h), Or.inl (Or.inl ⟨hx, hy⟩)⟩

lemma Q_neighbors_A {q : Fin 400} (hq : q ∈ Q) : A.filter (graph.Adj q) = A₀ := by
  ext y
  simp only [Finset.mem_filter, mem_A, mem_A₀, adj_iff]
  rw [mem_Q] at hq
  dsimp only [halfAdj]
  omega

lemma Q_misses_D {q : Fin 400} (hq : q ∈ Q) :
    D.filter (fun y => ¬ graph.Adj q y) = ∅ := by
  ext y
  simp only [Finset.mem_filter, mem_D, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hy
  rw [mem_Q] at hq
  rw [adj_iff]
  dsimp only [halfAdj]
  omega

lemma D_misses_Q {x : Fin 400} (hx : x ∈ D) :
    Q.filter (fun y => ¬ graph.Adj x y) = ∅ := by
  ext y
  simp only [Finset.mem_filter, mem_Q, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hy
  rw [mem_D] at hx
  rw [adj_iff]
  dsimp only [halfAdj]
  omega

lemma D_misses_A {x : Fin 400} (hx : x ∈ D) :
    A.filter (fun y => ¬ graph.Adj x y) = ∅ := by
  ext y
  simp only [Finset.mem_filter, mem_A, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hy
  rw [mem_D] at hx
  rw [adj_iff]
  dsimp only [halfAdj]
  omega

lemma D_neighbors_A {x : Fin 400} (hx : x ∈ D) : A.filter (graph.Adj x) = A := by
  apply Finset.filter_eq_self.mpr
  intro y hy
  rw [mem_D] at hx
  rw [mem_A] at hy
  rw [adj_iff]
  dsimp only [halfAdj]
  omega

lemma no_cycle_200 : ¬ cycleGraph 200 ⊑ graph := by
  classical
  rintro ⟨f⟩
  have hstep (i : Fin 200) : graph.Adj (f i) (f (i + 1)) := by
    apply f.toHom.map_adj
    rw [cycleGraph_adj]
    right
    simp
  let p : Fin 200 → Fin 200 := fun i => ⟨(f i).val, adj_active (hstep i)⟩
  have pinj : Function.Injective p := by
    intro i j hij
    apply f.injective
    apply Fin.ext
    exact congrArg (fun z : Fin 200 => z.val) hij
  let e : Fin 200 ≃ Fin 200 := Equiv.ofBijective p
    ⟨pinj, Finite.surjective_of_injective pinj⟩
  let q : Fin 90 → Fin 200 := fun i => ⟨90 + i.val, by omega⟩
  have hq (i : Fin 90) : f (e.symm (q i)) ∈ Q := by
    have he := congrArg Fin.val (e.apply_symm_apply (q i))
    change (f (e.symm (q i))).val = 90 + i.val at he
    rw [mem_Q, he]
    constructor <;> omega
  let next : Fin 90 → NQ := fun i =>
    ⟨f (e.symm (q i) + 1), adj_Q (hq i) (hstep (e.symm (q i)))⟩
  have nextinj : Function.Injective next := by
    intro i j hij
    have hf := f.injective (congrArg Subtype.val hij)
    have he : e.symm (q i) = e.symm (q j) := add_right_cancel hf
    have hqeq := congrArg Fin.val (e.symm.injective he)
    change 90 + i.val = 90 + j.val at hqeq
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective next nextinj
  simp only [Fintype.card_fin, Fintype.card_coe, card_NQ] at hcard
  omega

theorem not_H3 : ¬ H3 := by
  intro h
  apply no_cycle_200
  apply h 100 1 graph A Q D D (by norm_num) (by norm_num) (by norm_num)
    A_disjoint_Q A_disjoint_D Q_disjoint_D (Finset.Subset.refl _) ?_ clique_A ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · omega
  · rw [card_A] <;> norm_num
  · rw [card_A, card_Q, card_D] <;> norm_num
  · rw [card_A, card_Q] <;> norm_num
  · rw [card_A, card_D] <;> norm_num
  · intro q hq
    rw [Q_neighbors_A hq, Q_misses_D hq, card_A, card_A₀, Finset.card_empty]
    norm_num
  · intro x hx
    rw [D_misses_Q hx, D_misses_A hx, Finset.card_empty]
    norm_num
  · intro x hx
    rw [D_neighbors_A hx, card_A]
    norm_num

#print axioms no_cycle_200
#print axioms not_H3

end EC3H3Counterexample
