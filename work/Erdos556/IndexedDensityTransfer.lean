import RegularityDensityTransfer

/-!
Indexed host-density transfer, compatible with IndexedCommonRegularity and
the reduced multicolouring. This transports the checked unweighted deficit
bound to unions of arbitrary indexed cluster classes. New proof: @fqlx.
The underlying factor-four lift is credited in RegularityDensityTransfer.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem lift_density_indexed_of_bad_pairs
    {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (parts : I → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2*w)
    (A B : Finset I) (bad : Finset (I×I))
    (d α : ℝ) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hbad : bad ⊆ A×ˢB)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad →
      1-2*d ≤ (G.edgeDensity (parts i) (parts j) : ℝ))
    (hbudget : 2*d*A.card*B.card+bad.card ≤ α/4*A.card*B.card) :
    (1-α)*((A.biUnion parts).card : ℝ)*(B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter (G.Adj x)).card : ℝ) := by
  classical
  have hinj : Function.Injective parts := by
    intro i j he
    by_contra hij
    obtain ⟨v,hv⟩ := hne i
    apply Finset.disjoint_left.mp (hdisj hij) hv
    rw [←he]
    exact hv
  let P : Finpartition (univ.biUnion parts) := {
    parts := univ.image parts
    supIndep := by
      apply Finset.supIndep_iff_pairwiseDisjoint.mpr
      intro X hX Y hY hXY
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      obtain ⟨j,_,rfl⟩ := mem_image.mp hY
      exact hdisj (fun h => hXY (congrArg parts h))
    sup_parts := by simp only [sup_image,Function.id_comp,sup_eq_biUnion]
    bot_notMem := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact (hne i).ne_empty hi }
  have hA : A.image parts ⊆ P.parts :=
    image_subset_image (subset_univ A)
  have hB : B.image parts ⊆ P.parts :=
    image_subset_image (subset_univ B)
  have hcardA : (A.image parts).card=A.card := card_image_of_injective A hinj
  have hcardB : (B.image parts).card=B.card := card_image_of_injective B hinj
  let badParts := bad.image (fun ij => (parts ij.1,parts ij.2))
  have hbadParts : badParts ⊆ (A.image parts)×ˢ(B.image parts) := by
    intro XY hXY
    obtain ⟨ij,hij,rfl⟩ := mem_image.mp hXY
    have hh := mem_product.mp (hbad hij)
    exact mem_product.mpr ⟨mem_image.mpr ⟨ij.1,hh.1,rfl⟩,
      mem_image.mpr ⟨ij.2,hh.2,rfl⟩⟩
  have hbadCard : badParts.card ≤ bad.card := card_image_le
  have hresult := lift_density_of_bad_pairs P G (A.image parts) (B.image parts) badParts
    hA hB w (by
      intro X hX
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      exact hw i) d α hd hα hbadParts (by
      intro X hX Y hY hnot
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
      apply hgood i hi j hj
      exact fun hij => hnot (mem_image.mpr ⟨(i,j),hij,rfl⟩)) (by
      rw [hcardA,hcardB]
      exact (add_le_add le_rfl (Nat.cast_le.mpr hbadCard)).trans hbudget)
  simpa only [sup_image,Function.id_comp,sup_eq_biUnion] using hresult

theorem lift_density_indexed_of_bad_pair_fraction
    {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (parts : I → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2*w)
    (A B : Finset I) (bad : Finset (I×I))
    (d β : ℝ) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hbad : bad ⊆ A×ˢB)
    (hbadSize : (bad.card : ℝ) ≤ β*A.card*B.card)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad →
      1-2*d ≤ (G.edgeDensity (parts i) (parts j) : ℝ)) :
    (1-(8*d+4*β))*((A.biUnion parts).card : ℝ)*(B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter (G.Adj x)).card : ℝ) := by
  apply lift_density_indexed_of_bad_pairs G parts hdisj hne w hw A B bad d (8*d+4*β)
    hd (by positivity) hbad hgood
  calc
    _ ≤ 2*d*A.card*B.card+β*A.card*B.card := add_le_add le_rfl hbadSize
    _ = (8*d+4*β)/4*A.card*B.card := by ring

end CommonRegularity

#print axioms CommonRegularity.lift_density_indexed_of_bad_pairs
#print axioms CommonRegularity.lift_density_indexed_of_bad_pair_fraction
