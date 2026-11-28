import EC1HubTypes
import EC1DegreeTypes

open Finset SimpleGraph
open scoped BigOperators

namespace EC1RegularPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three colour degrees into a set not containing the vertex add to its size. -/
theorem colour_degree_sum
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Finset V) (v : V) (hv : v ∉ W) :
    (W.filter ((c 0).Adj v)).card + (W.filter ((c 1).Adj v)).card +
      (W.filter ((c 2).Adj v)).card = W.card := by
  have hd (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (W.filter ((c i).Adj v)) (W.filter ((c j).Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact hij (hunique i j v w (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have heq : (W.filter ((c 0).Adj v) ∪ W.filter ((c 1).Adj v)) ∪
      W.filter ((c 2).Adj v) = W := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact (mem_filter.mp hw).1
        · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp hw).1
    · intro hw
      obtain ⟨i, hi⟩ := hcover v w (fun he => hv (he ▸ hw))
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,hi⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,hi⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,hi⟩)
  rw [← card_union_of_disjoint (hd 0 1 (by decide)),
    ← card_union_of_disjoint (disjoint_union_left.mpr
      ⟨hd 0 2 (by decide),hd 1 2 (by decide)⟩), heq]

/-- A vertex outside the cores, and of none of the six special types, can be
assigned to a block with at most twelve missing neighbours in every other core. -/
theorem nonspecial_assignment
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Fin 4 → Finset V) (hsize : ∀ i, 16 ≤ (W i).card)
    (v : V) (hout : ∀ i, v ∉ W i)
    (hn : ∀ k, ¬ EC1HubTypes.Special c W k v) :
    ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12 := by
  let d : Fin 4 → Fin 3 → ℕ := fun b k => ((W b).filter ((c k).Adj v)).card
  have hsum : ∀ b, d b 0 + d b 1 + d b 2 = (W b).card :=
    fun b => colour_degree_sum c hcover hunique (W b) v (hout b)
  obtain ⟨i,hi⟩ := EC1TerminalCertificates.regular_vertex_assignment
    (fun b => (W b).card) d hsize hsum
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (0,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (0,1))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (1,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (1,1))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (2,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (2,1))
  refine ⟨i,?_⟩
  intro j hji
  have h := hi j hji
  change (W j).card ≤ ((W j).filter ((c (EC1Pattern.pairColour i j)).Adj v)).card + 12 at h
  have hs := card_filter_add_card_filter_not (s := W j)
    ((c (EC1Pattern.pairColour i j)).Adj v)
  omega

/-- Add each ordinary outside vertex to one core, leaving exactly the special
vertices unassigned. The total number of added vertices does not increase. -/
theorem exists_regular_partition
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Fin 4 → Finset V) (hsize : ∀ i, 16 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    let F := univ.filter (fun v => (∀ i, v ∉ W i) ∧
      ∃ k, EC1HubTypes.Special c W k v)
    ∃ T : Fin 4 → Finset V,
      (∀ i, W i ⊆ T i) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      univ.biUnion T = univ \ F ∧
      (∀ i, ∀ v ∈ T i \ W i, ∀ j, j ≠ i →
        ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) ∧
      (∑ i, (T i \ W i).card) ≤
        (univ.filter (fun v => ∀ i, v ∉ W i)).card := by
  classical
  dsimp only
  let F := univ.filter (fun v => (∀ i, v ∉ W i) ∧
    ∃ k, EC1HubTypes.Special c W k v)
  let E := univ.filter (fun v => (∀ i, v ∉ W i) ∧
    ∀ k, ¬ EC1HubTypes.Special c W k v)
  have hassign (v : E) : ∃ i : Fin 4, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12 := by
    have hv := (mem_filter.mp v.property).2
    exact nonspecial_assignment c hcover hunique W hsize v hv.1 hv.2
  choose g hg using hassign
  let f : V → Fin 4 := fun v => if hv : v ∈ E then g ⟨v,hv⟩ else 0
  have hf (v : V) (hv : v ∈ E) : ∀ j, j ≠ f v →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour (f v) j)).Adj v w)).card ≤ 12 := by
    simpa only [f, dif_pos hv] using hg ⟨v,hv⟩
  let T : Fin 4 → Finset V := fun i => W i ∪ E.filter (fun v => f v = i)
  have hEout {v : V} (hv : v ∈ E) (i : Fin 4) : v ∉ W i :=
    (mem_filter.mp hv).2.1 i
  have hdiff (i : Fin 4) : T i \ W i = E.filter (fun v => f v = i) := by
    ext v
    simp only [T, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨hv,hn⟩
      exact hv.resolve_left hn
    · intro hv
      exact ⟨Or.inr hv,hEout hv.1 i⟩
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · exact fun _ => subset_union_left
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases mem_union.mp hi with hi | hi
    · rcases mem_union.mp hj with hj | hj
      · exact Finset.disjoint_left.mp (hdis i j hij) hi hj
      · exact hEout (mem_filter.mp hj).1 i hi
    · rcases mem_union.mp hj with hj | hj
      · exact hEout (mem_filter.mp hi).1 j hj
      · exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨i,hi⟩
      intro hF
      have hF' := (mem_filter.mp hF).2
      rcases mem_union.mp hi with hi | hi
      · exact hF'.1 i hi
      · obtain ⟨k,hk⟩ := hF'.2
        exact (mem_filter.mp (mem_filter.mp hi).1).2.2 k hk
    · intro hv
      by_cases hout : ∀ i, v ∉ W i
      · have hn : ∀ k, ¬ EC1HubTypes.Special c W k v := by
          intro k hk
          exact hv (mem_filter.mpr ⟨mem_univ _,hout,k,hk⟩)
        have hE : v ∈ E := mem_filter.mpr ⟨mem_univ _,hout,hn⟩
        exact ⟨f v, mem_union_right _ (mem_filter.mpr ⟨hE,rfl⟩)⟩
      · push_neg at hout
        obtain ⟨i,hi⟩ := hout
        exact ⟨i,mem_union_left _ hi⟩
  · intro i v hv j hji
    rw [hdiff] at hv
    obtain ⟨hvE,hfi⟩ := mem_filter.mp hv
    subst i
    exact hf v hvE j hji
  · simp_rw [hdiff]
    have heq : (∑ i : Fin 4, (E.filter (fun v => f v = i)).card) = E.card := by
      simpa using (sum_card_fiberwise_eq_card_filter E (univ : Finset (Fin 4)) f)
    rw [heq]
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

end EC1RegularPartition

#print axioms EC1RegularPartition.colour_degree_sum
#print axioms EC1RegularPartition.nonspecial_assignment
#print axioms EC1RegularPartition.exists_regular_partition
