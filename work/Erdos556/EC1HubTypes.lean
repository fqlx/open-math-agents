import EC1SpecialVertices
import EC1Pattern

open Finset SimpleGraph

namespace EC1HubTypes

def HubType {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C D : Finset V) (v : V) : Prop :=
  (4 ≤ (A.filter (G.Adj v)).card ∧ 4 ≤ (C.filter (G.Adj v)).card) ∨
  (4 ≤ (B.filter (G.Adj v)).card ∧ 4 ≤ (D.filter (G.Adj v)).card)

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C D : Finset V) (v : V) :
    Decidable (HubType G A B C D v) := by unfold HubType; infer_instance

theorem cycle_of_same_type {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huT : HubType G A B C D u) (hvT : HubType G A B C D v) :
    cycleGraph (2 * m) ⊑ G := by
  rcases huT with ⟨huA,huC⟩ | ⟨huB,huD⟩
  · rcases hvT with ⟨hvA,hvC⟩ | ⟨hvB,hvD⟩
    · exact EC1SpecialVertices.cycle_of_same_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD u v huv hu hv
        (by omega) (by omega) (by omega) (by omega)
    · exact EC1SpecialVertices.cycle_of_opposite_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD u v huv hu hv
        (by omega) (by omega) (by omega) (by omega)
  · rcases hvT with ⟨hvA,hvC⟩ | ⟨hvB,hvD⟩
    · exact EC1SpecialVertices.cycle_of_opposite_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD v u huv.symm hv hu
        (by omega) (by omega) (by omega) (by omega)
    · have hdis' : Disjoint (B ∪ A) (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hdis
      have hu' : u ∉ (B ∪ A) ∪ (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hu
      have hv' : v ∉ (B ∪ A) ∪ (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hv
      exact EC1SpecialVertices.cycle_of_same_orientation_hubs G B A D C m hm
        hB hA hD hC hABdis.symm hCDdis.symm hdis'
        (fun b hb a ha => (hAB a ha b hb).symm)
        (fun d hd c hc => (hCD c hc d hd).symm) u v huv hu' hv'
        (by omega) (by omega) (by omega) (by omega)

/-- The six special types are the two ways of linking the two components of
each prescribed color.  Columns 0--1 and 2--3 are the two component pairs. -/
def typeBlocks (k : Fin 3 × Fin 2) : Fin 4 → Fin 4 :=
  ![![![0,1,2,3], ![0,1,3,2]],
    ![![0,2,1,3], ![0,2,3,1]],
    ![![0,3,1,2], ![0,3,2,1]]] k.1 k.2

theorem typeBlocks_injective (k : Fin 3 × Fin 2) :
    Function.Injective (typeBlocks k) := by
  rcases k with ⟨c,t⟩
  fin_cases c <;> fin_cases t <;> decide

theorem typeBlocks_colour (k : Fin 3 × Fin 2) :
    EC1Pattern.pairColour (typeBlocks k 0) (typeBlocks k 1) = k.1 ∧
    EC1Pattern.pairColour (typeBlocks k 2) (typeBlocks k 3) = k.1 := by
  rcases k with ⟨c,t⟩
  fin_cases c <;> fin_cases t <;> decide

def Special {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (k : Fin 3 × Fin 2) (v : V) : Prop :=
  HubType (c k.1) (W (typeBlocks k 0)) (W (typeBlocks k 1))
    (W (typeBlocks k 2)) (W (typeBlocks k 3)) v

instance {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (k : Fin 3 × Fin 2) (v : V) :
    Decidable (Special c W k v) := by unfold Special; infer_instance

theorem special_unique {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hsize : ∀ i, m / 2 + 4 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2 * m) ⊑ c i)
    (k : Fin 3 × Fin 2) (u v : V)
    (hu : ∀ i, u ∉ W i) (hv : ∀ i, v ∉ W i)
    (huT : Special c W k u) (hvT : Special c W k v) : u = v := by
  by_contra huv
  have hinj := typeBlocks_injective k
  have hd (i j : Fin 4) (hij : i ≠ j) :
      Disjoint (W (typeBlocks k i)) (W (typeBlocks k j)) :=
    hdis _ _ (fun h => hij (hinj h))
  have hdu : Disjoint (W (typeBlocks k 0) ∪ W (typeBlocks k 1))
      (W (typeBlocks k 2) ∪ W (typeBlocks k 3)) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hd 0 2 (by decide), hd 0 3 (by decide)⟩,
      ⟨hd 1 2 (by decide), hd 1 3 (by decide)⟩⟩
  have h01 : ∀ x ∈ W (typeBlocks k 0), ∀ y ∈ W (typeBlocks k 1), (c k.1).Adj x y := by
    intro x hx y hy
    simpa only [(typeBlocks_colour k).1] using
      hjoin _ _ (fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)) x hx y hy
  have h23 : ∀ x ∈ W (typeBlocks k 2), ∀ y ∈ W (typeBlocks k 3), (c k.1).Adj x y := by
    intro x hx y hy
    simpa only [(typeBlocks_colour k).2] using
      hjoin _ _ (fun h => (by decide : (2 : Fin 4) ≠ 3) (hinj h)) x hx y hy
  apply hno k.1
  exact cycle_of_same_type (c k.1) _ _ _ _ m hm
    (hsize _) (hsize _) (hsize _) (hsize _)
    (hd 0 1 (by decide)) (hd 2 3 (by decide)) hdu h01 h23 u v huv
    (by simp only [mem_union, not_or]; exact ⟨⟨hu _,hu _⟩,hu _,hu _⟩)
    (by simp only [mem_union, not_or]; exact ⟨⟨hv _,hv _⟩,hv _,hv _⟩)
    huT hvT

theorem special_union_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hsize : ∀ i, m / 2 + 4 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2 * m) ⊑ c i) :
    (univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v)).card ≤ 6 := by
  classical
  let S : (Fin 3 × Fin 2) → Finset V :=
    fun k => univ.filter (fun v => (∀ i, v ∉ W i) ∧ Special c W k v)
  have hS : ∀ k, (S k).card ≤ 1 := by
    intro k
    apply card_le_one.mpr
    intro u hu v hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    exact special_unique c W m hm hsize hdis hjoin hno k u v hu'.1 hv'.1 hu'.2 hv'.2
  have hsub : univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v) ⊆
      univ.biUnion S := by
    intro v hv
    obtain ⟨hout,k,hk⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hout,hk⟩⟩
  calc
    _ ≤ (univ.biUnion S).card := card_le_card hsub
    _ ≤ ∑ k, (S k).card := card_biUnion_le
    _ ≤ ∑ _k : Fin 3 × Fin 2, 1 := sum_le_sum (fun k _ => hS k)
    _ = 6 := by simp

#print axioms special_unique
#print axioms special_union_card_le_six

end EC1HubTypes
