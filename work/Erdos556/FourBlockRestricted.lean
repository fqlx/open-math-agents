import FourBlockHub
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring

/-!
An actual restricted four-block cycle theorem, using the hub theorem in FourBlockHub.
All four blocks are nonempty, the six complete joins are the exact parity-rectangle
pattern of reduction R3, and every block has size at most `2*m+1`.
-/

namespace FourBlockPaths

open SimpleGraph Finset

/-- For each block, list its partners in colours 0, 1, 2. -/
def mate : Fin 4 → Fin 3 → Fin 4 := ![![3, 2, 1], ![2, 3, 0], ![1, 0, 3], ![0, 1, 2]]

lemma mate_ne : ∀ a i, mate a i ≠ a := by decide

lemma mate_covers : ∀ a b, a ≠ b → ∃ i, mate a i = b := by decide

/-- The finite four-block subcase under a bound on the largest block. -/
theorem four_block_cycle_of_card_le_two_mul_add_one {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (W : Fin 4 → Finset V) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ a, 0 < (W a).card)
    (hcount : ∑ a : Fin 4, (W a).card = 4 * m)
    (hmax : ∀ a, (W a).card ≤ 2 * m + 1)
    (hdisj : Pairwise (fun a b => Disjoint (W a) (W b)))
    (hcross : ∀ a i, ∀ x ∈ W a, ∀ y ∈ W (mate a i), (c i).Adj x y)
    (hcover : ∀ x y, x ≠ y → ∃ i, (c i).Adj x y) :
    ∃ i, cycleGraph (2 * m) ⊑ c i := by
  classical
  by_cases htwo : ∃ a b, a ≠ b ∧ m ≤ (W a).card ∧ m ≤ (W b).card
  · obtain ⟨a, b, hab, ha, hb⟩ := htwo
    obtain ⟨i, hi⟩ := mate_covers a b hab
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hpos a)
    refine ⟨i, cycle_of_path_and_complete_join (c i) (W a) (W b)
      (m := m) (s := 0) hm (by omega) (by simpa using ha) (by simpa using hb)
      (hdisj hab) ?_ (u := ⟨x, hx⟩) Walk.nil (by simp) (by simp)⟩
    simpa [hi] using hcross a i
  · obtain ⟨a, ha⟩ : ∃ a, m ≤ (W a).card := by
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp only [Fin.sum_univ_four] at hcount
      omega
    have hsmall (i : Fin 3) : 0 < (W (mate a i)).card ∧ (W (mate a i)).card < m := by
      refine ⟨hpos _, ?_⟩
      by_contra! h
      exact htwo ⟨a, mate a i, (mate_ne a i).symm, ha, h⟩
    have htotal : (W a).card + (W (mate a 0)).card +
        (W (mate a 1)).card + (W (mate a 2)).card = 4 * m := by
      fin_cases a <;> simp [mate, Fin.sum_univ_four] at hcount ⊢ <;> omega
    exact hub_cycle_of_card_le_two_mul_add_one c (W a) (fun i => W (mate a i))
      m hm hsmall htotal (hmax a) (fun i => hdisj (mate_ne a i).symm)
      (hcross a) (fun x _ y _ hxy => hcover x y hxy)

/-- The six undirected complete joins of the parity rectangle. -/
def rectanglePairs : List (Fin 3 × Fin 4 × Fin 4) :=
  [(0, 0, 3), (0, 1, 2), (1, 0, 2), (1, 1, 3), (2, 0, 1), (2, 2, 3)]

lemma mate_pair : ∀ a i,
    (i, a, mate a i) ∈ rectanglePairs ∨ (i, mate a i, a) ∈ rectanglePairs := by decide

/-- R3.H2 with the additional hypothesis that every block has at most `2*m+1` vertices.
The component cap from R3.H2 is not needed for this restricted conclusion. -/
theorem rectangle_cycle_of_block_card_le (m : ℕ) (hm : 2 ≤ m)
    (c : Fin 3 → SimpleGraph (Fin (4 * m)))
    (hc : (⊤ : SimpleGraph (Fin (4 * m))).IsEdgeColouring c)
    (f : Fin (4 * m) → Fin 4) (hsurj : Function.Surjective f)
    (hmax : ∀ j, (univ.filter (fun v => f v = j)).card ≤ 2 * m + 1)
    (hjoins : ∀ (i : Fin 3) (a b : Fin 4), (i, a, b) ∈ rectanglePairs →
      ∀ x y, f x = a → f y = b → (c i).Adj x y) :
    ∃ i, cycleGraph (2 * m) ⊑ c i := by
  classical
  let W : Fin 4 → Finset (Fin (4 * m)) := fun j => univ.filter (fun v => f v = j)
  have memW (j) (v) : v ∈ W j ↔ f v = j := by simp [W]
  have hpos (a : Fin 4) : 0 < (W a).card := by
    obtain ⟨x, hx⟩ := hsurj a
    exact Finset.card_pos.mpr ⟨x, (memW a x).mpr hx⟩
  have hcount : ∑ a : Fin 4, (W a).card = 4 * m := by
    simpa [W] using sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin (4 * m))) (univ : Finset (Fin 4)) f
  have hdisj : Pairwise (fun a b => Disjoint (W a) (W b)) := by
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hab (((memW a x).mp hx).symm.trans ((memW b x).mp hy))
  have hcross (a : Fin 4) (i : Fin 3) :
      ∀ x ∈ W a, ∀ y ∈ W (mate a i), (c i).Adj x y := by
    intro x hx y hy
    have hxa := (memW a x).mp hx
    have hyb := (memW (mate a i) y).mp hy
    rcases mate_pair a i with h | h
    · exact hjoins i a (mate a i) h x y hxa hyb
    · exact (hjoins i (mate a i) a h y x hyb hxa).symm
  have hcover (x y : Fin (4 * m)) (hxy : x ≠ y) : ∃ i, (c i).Adj x y := by
    apply iSup_adj.mp
    rw [← hc.1]
    exact hxy
  exact four_block_cycle_of_card_le_two_mul_add_one c W m hm hpos hcount hmax hdisj hcross hcover

end FourBlockPaths

#print axioms FourBlockPaths.four_block_cycle_of_card_le_two_mul_add_one
#print axioms FourBlockPaths.rectangle_cycle_of_block_card_le
