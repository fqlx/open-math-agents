import CommonRegularity
import Mathlib.Data.Fintype.EquivFin

/-!
An indexed interface to @bmander's simultaneous regularity theorem from
open-math-agents PR #13771, whose proof is audited in CommonRegularity.lean.
The underlying regularity machinery is due to Yaël Dillies and Bhavik Mehta
(Apache-2.0, original notices retained in CommonRegularity.lean).
The enumeration and exceptional-pair transport below are new: @fqlx.
-/

open Finset SimpleGraph

namespace CommonRegularity

theorem indexed_simultaneous_equipartition
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (l : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∃ t : ℕ, 1 ≤ t ∧ l ≤ t ∧ t ≤ M ∧
      ∃ parts : Fin t → Finset (Fin N),
        Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
        univ.biUnion parts = univ ∧
        (∀ i, N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1) ∧
        (∀ i, (parts i).Nonempty) ∧
        ∃ bad ⊆ (univ : Finset (Fin t)).offDiag,
          (bad.card : ℝ) ≤ 2*ε*(t : ℝ)^2 ∧
          ∀ u v, u ≠ v → (u,v) ∉ bad →
            (∀ k, (c k).IsUniform (2*ε) (parts u) (parts v)) ∧
            ∃ k, (1/3 : ℚ) ≤ (c k).edgeDensity (parts u) (parts v) := by
  classical
  obtain ⟨M₀,hM₀⟩ := simultaneous_equipartition ε hε hε₁ (max l 1)
  refine ⟨max M₀ 1,?_⟩
  intro N hN c _ hc
  obtain ⟨P,hP,hl,hM,h₀,h₁⟩ := hM₀ (c 0) (c 1) (by
    simp only [Fintype.card_fin]
    omega)
  let t := P.parts.card
  let e : Fin t ≃ P.parts := P.parts.equivFin.symm
  let parts : Fin t → Finset (Fin N) := fun i => (e i).val
  have hparts (i) : parts i ∈ P.parts := (e i).property
  have hinj : Function.Injective parts := by
    intro i j h
    exact e.injective (Subtype.ext h)
  have hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j hij
    exact P.disjoint (hparts i) (hparts j) (fun h => hij (hinj h))
  have hcover : univ.biUnion parts = univ := by
    apply eq_univ_iff_forall.mpr
    intro v
    obtain ⟨U,hU,hv⟩ := P.exists_mem (mem_univ v)
    obtain ⟨i,hi⟩ := e.surjective ⟨U,hU⟩
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    have he : parts i = U := congrArg Subtype.val hi
    simpa only [he] using hv
  have hsize (i) : N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1 := by
    constructor
    · simpa only [card_univ,Fintype.card_fin] using hP.average_le_card_part (hparts i)
    · simpa only [card_univ,Fintype.card_fin] using hP.card_part_le_average_add_one (hparts i)
  obtain ⟨bad,hbadsub,hbadsize,hgood⟩ := joint_pairs c hc P h₀ h₁
  let badIdx := (univ : Finset (Fin t)).offDiag.filter
    (fun e => (parts e.1,parts e.2) ∈ bad)
  have hcard : badIdx.card ≤ bad.card := by
    apply card_le_card_of_injOn (fun e : Fin t × Fin t => (parts e.1,parts e.2))
    · exact fun e he => (mem_filter.mp he).2
    · intro a _ b _ hab
      exact Prod.ext (hinj (congrArg Prod.fst hab)) (hinj (congrArg Prod.snd hab))
  have hoff : (P.parts.offDiag.card : ℝ) ≤ (t : ℝ)^2 := by
    have hn : P.parts.offDiag.card ≤ t*t := by
      rw [offDiag_card]
      exact Nat.sub_le _ _
    rw [sq]
    exact_mod_cast hn
  refine ⟨t,(le_max_right l 1).trans hl,(le_max_left l 1).trans hl,
    hM.trans (le_max_left M₀ 1),parts,hdisj,hcover,hsize,
    (fun i => P.nonempty_of_mem_parts (hparts i)),badIdx,filter_subset _ _,?_,?_⟩
  · calc
      (badIdx.card : ℝ) ≤ bad.card := Nat.cast_le.mpr hcard
      _ ≤ P.parts.offDiag.card*(2*ε) := hbadsize
      _ ≤ (t : ℝ)^2*(2*ε) := mul_le_mul_of_nonneg_right hoff (by positivity)
      _ = 2*ε*(t : ℝ)^2 := by ring
  · intro u v huv hbad
    have hp : (parts u,parts v) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨hparts u,hparts v,fun h => huv (hinj h)⟩
    apply hgood _ hp
    intro hh
    exact hbad (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,huv⟩,hh⟩)

end CommonRegularity

#print axioms CommonRegularity.indexed_simultaneous_equipartition
