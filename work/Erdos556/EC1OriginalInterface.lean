import EC1Pattern
import EC1Parameters
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Prod

open Finset SimpleGraph Filter
open scoped BigOperators

namespace EC1OriginalInterface

/-- The original accepted R1.H1 interface, repeated here only to permit a
narrow-import check of the conversion. The final theorem uses the actual R1.H1. -/
def OriginalEC1 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

/-- Count a bipartite relation using its degrees. This is the cardinality
adapter already used in the checked EC2 interface proof. -/
theorem relation_count {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r] :
    Nat.card {e : V × V // e.1 ∈ X ∧ e.2 ∈ Y ∧ r e.1 e.2} =
      ∑ x ∈ X, (Y.filter (r x)).card := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : V => x ∈ X ∧ y ∈ Y ∧ r x y)), Fintype.card_sigma]
  calc
    _ = ∑ x : V, if x ∈ X then (Y.filter (r x)).card else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X
      · simp only [if_pos hx, Fintype.card_subtype]
        congr 1
        ext y
        simp [hx]
      · simp [hx]
    _ = _ := by simp

theorem relation_count_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r]
    (hr : ∀ x y, r x y → r y x) :
    (∑ x ∈ X, (Y.filter (r x)).card) = ∑ y ∈ Y, (X.filter (r y)).card := by
  rw [← relation_count X Y r, ← relation_count Y X r]
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      hr _ _ e.property.2.2⟩
    invFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      hr _ _ e.property.2.2⟩
    left_inv := fun e => by cases e; rfl
    right_inv := fun e => by cases e; rfl }

/-- Convert the finite EC1 theorem to the exact original quantifiers and
colour convention. The finite theorem is supplied by the actual absorption proof. -/
theorem original_of_finite
    (hfinite : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
      (W : Fin 4 → Finset V) (m : ℕ), 1000000000 ≤ m →
      Fintype.card V = 4*m →
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
      (∑ i, (W i).card) = 4*m →
      ∀ α : ℝ, α ≤ EC1Parameters.alpha0 →
      (∀ i, (1-α)*(m : ℝ) ≤ (W i).card) →
      (∀ i j, i ≠ j →
        (1-α)*((W i).card : ℝ)*(W j).card ≤
          ∑ x ∈ W i, (((W j).filter ((c (EC1Pattern.pairColour i j)).Adj x)).card : ℝ)) →
      (∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y) →
      (∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j) →
      ∃ i, cycleGraph (2*m) ⊑ c i) : OriginalEC1 := by
  classical
  refine ⟨EC1Parameters.alpha0,EC1Parameters.alpha0_pos,?_⟩
  intro α _ hα
  filter_upwards [Filter.eventually_ge_atTop (2*1000000000)] with n hn
  intro heven
  obtain ⟨m,rfl⟩ := heven
  have hlen : m+m=2*m := by omega
  rw [hlen,show 2*(2*m)=4*m by omega]
  intro c hcolour f hsize hdensity
  letI : ∀ i, DecidableRel (c i).Adj := fun i => Classical.decRel _
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c' := fun i => c (σ i)
  let W (j : Fin 4) : Finset (Fin (4*m)) := univ.filter (fun v => f v=j)
  let B (S : Finset (Fin 4)) : Finset (Fin (4*m)) := univ.filter (fun v => f v∈S)
  have b_single (j : Fin 4) : B {j}=W j := by ext v; simp [B,W]
  have count (S : Finset (Fin 4)) :
      Nat.card {v : Fin (4*m) // f v∈S} = (B S).card := by
    simp [B,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have pair_count (k : Fin 3) (S T : Finset (Fin 4)) :
      Nat.card {e : Fin (4*m) × Fin (4*m) //
        f e.1∈S ∧ f e.2∈T ∧ (c k).Adj e.1 e.2} =
        ∑ x ∈ B S, ((B T).filter ((c k).Adj x)).card := by
    simpa only [B,mem_filter,mem_univ,true_and] using
      relation_count (B S) (B T) ((c k).Adj)
  have dense (k : Fin 3) (S T : Finset (Fin 4))
      (hmem : (k,S,T) ∈
        ([(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1-α)*((B S).card : ℝ)*(B T).card ≤
        ∑ x ∈ B S, (((B T).filter ((c k).Adj x)).card : ℝ) := by
    have h := hdensity k S T hmem
    rw [count S,count T,pair_count k S T] at h
    push_cast at h
    exact h
  have hmem (i j : Fin 4) (hij : i < j) :
      (σ (EC1Pattern.pairColour i j),{i},{j}) ∈
        ([(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) := by
    revert i j
    decide
  have hdense_up (i j : Fin 4) (hij : i < j) :
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
    simpa only [b_single] using dense _ _ _ (hmem i j hij)
  have hdense (i j : Fin 4) (hij : i≠j) :
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
    by_cases hlt : i < j
    · exact hdense_up i j hlt
    have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    calc
      _ = (1-α)*((W j).card : ℝ)*(W i).card := by ring
      _ ≤ ∑ x ∈ W j, (((W i).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
        simpa only [EC1Pattern.pairColour_symm j i] using hdense_up j i hgt
      _ = _ := by
        exact_mod_cast relation_count_symm (W j) (W i)
          ((c' (EC1Pattern.pairColour i j)).Adj) (fun _ _ h => h.symm)
  have hdis (i j : Fin 4) (hij : i≠j) : Disjoint (W i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hsum : (∑ i, (W i).card)=4*m := by
    simpa [W] using sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin (4*m))) (univ : Finset (Fin 4)) f
  have hlower (i : Fin 4) : (1-α)*(m : ℝ) ≤ (W i).card := by
    have h := hsize i
    have hc : Nat.card {v : Fin (4*m) // f v=i} = (W i).card := by
      simp [W,Nat.card_eq_fintype_card,Fintype.card_subtype]
    have heq : (1-α)*((2*m : ℕ) : ℝ)/2=(1-α)*(m : ℝ) := by push_cast; ring
    rwa [hc,heq] at h
  have hcover (x y : Fin (4*m)) (hxy : x≠y) : ∃ k, (c' k).Adj x y := by
    have h : (⊤ : SimpleGraph (Fin (4*m))).Adj x y := hxy
    rw [hcolour.1,SimpleGraph.iSup_adj] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨σ.symm k,by simpa [c'] using hk⟩
  have hunique (i j : Fin 3) (x y : Fin (4*m))
      (hi : (c' i).Adj x y) (hj : (c' j).Adj x y) : i=j := by
    apply σ.injective
    by_contra hne
    exact SimpleGraph.disjoint_left.mp (hcolour.2 (σ i) (σ j) hne) x y hi hj
  obtain ⟨i,hi⟩ := hfinite c' W m (by omega) (by simp) hdis hsum α hα hlower hdense hcover hunique
  exact ⟨σ i,hi⟩

end EC1OriginalInterface

#print axioms EC1OriginalInterface.original_of_finite
