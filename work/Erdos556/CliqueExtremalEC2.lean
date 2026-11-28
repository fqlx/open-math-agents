import FourBlockExtremalGeometry
import FiniteRegimeArithmetic

/-!
The clique-core branch of quantitative stability gives the EC2 pattern.
Split the exclusive green clique into two almost equal blocks, retain X and
Y as the red and blue partner blocks, and assign all remaining vertices to
the X block. The density loss is paid by the explicit regime budget.
New proof: @fqlx.
-/

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem finite_ec2_of_weak_clique_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (p : RegimeParameters m h α μ δ) (hV : Fintype.card V=4*m)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : m-9*h+1 ≤ X.card) (hY : m-9*h+1 ≤ Y.card)
    (hW : (2-α/100)*m-58*h ≤ (W.card : ℝ))
    (hred : ExclusiveBetween c (σ 0) X W)
    (hblue : ExclusiveBetween c (σ 1) Y W)
    (hgreen : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (σ 2) u v) :
    FiniteEC2 c m α := by
  classical
  obtain ⟨W₀,hW₀,hW₀card⟩ := exists_subset_card_eq (Nat.div_le_self W.card 2)
  let W₁ := W\W₀
  have hW₁ : W₁ ⊆ W := sdiff_subset
  have hsplit : W₀.card+W₁.card=W.card := by
    simpa only [W₁,Nat.add_comm] using card_sdiff_add_card_eq_card hW₀
  have hhalf : W.card ≤ 2*W₀.card+1 := by omega
  have horder : W₀.card ≤ W₁.card := by omega
  have hWunion : W₀∪W₁=W := union_sdiff_of_subset hW₀
  have hWdis : Disjoint W₀ W₁ := disjoint_sdiff_self_right
  let U : Fin 4 → Finset V := ![W₀,W₁,X,Y]
  let τ : Equiv.Perm (Fin 3) :=
    ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)).trans σ
  have hUdis : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    exact four_blocks_disjoint W₀ W₁ X Y hWdis
      (hXW.mono_right hW₀).symm (hYW.mono_right hW₀).symm
      (hXW.mono_right hW₁).symm (hYW.mono_right hW₁).symm hXY
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast p.positiveH
  have hαm := mul_le_mul_of_nonneg_right p.alpha_small hm
  have hsmall := p.hAlpha
  have hXreal := p.cast_lower X.card hX
  have hYreal := p.cast_lower Y.card hY
  have hhalfReal : (W.card : ℝ) ≤ 2*(W₀.card : ℝ)+1 := by exact_mod_cast hhalf
  have hbalanced₀ : (1-α)*m ≤ (W₀.card : ℝ) := by nlinarith
  have hhalf₀ : (m : ℝ)/2 ≤ W₀.card := by nlinarith
  have hbalancedX := p.balanced_lower_of_near_m (X.card : ℝ) (by linarith)
  have hbalancedY := p.balanced_lower_of_near_m (Y.card : ℝ) (by linarith)
  have hUlower : ∀ i, (1-α)*m ≤ ((U i).card : ℝ) ∧ (m : ℝ)/2 ≤ (U i).card := by
    intro i
    fin_cases i
    · exact ⟨hbalanced₀,hhalf₀⟩
    · exact ⟨hbalanced₀.trans (Nat.cast_le.mpr horder),
        hhalf₀.trans (Nat.cast_le.mpr horder)⟩
    · exact hbalancedX
    · exact hbalancedY
  have hcount : (FinitePartitionExtension.outside U).card+W.card+X.card+Y.card=4*m := by
    have hu : (univ.biUnion U).card=∑ i, (U i).card :=
      card_biUnion (fun i _ j _ hij => hUdis i j hij)
    have he := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion U))
    rw [card_univ,hV,hu] at he
    change (FinitePartitionExtension.outside U).card+∑ i, (U i).card=4*m at he
    rw [Fin.sum_univ_four] at he
    change (FinitePartitionExtension.outside U).card+
      (W₀.card+W₁.card+X.card+Y.card)=4*m at he
    omega
  have hcountReal : ((FinitePartitionExtension.outside U).card : ℝ)+W.card+X.card+Y.card=4*m := by
    exact_mod_cast hcount
  have houtside : ((FinitePartitionExtension.outside U).card : ℝ) ≤ α/100*m+80*h := by
    nlinarith
  have hgood : ∀ k S T, (k,S,T) ∈ EC2Joins →
      ExclusiveBetween c (τ k) (S.biUnion U) (T.biUnion U) := by
    intro k S T hJ
    simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
    rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have hg : ExclusiveBetween c (σ 2) W₀ W₁ := by
        intro u hu v hv
        exact hgreen u (hW₀ hu) v (hW₁ hv) (hWdis.forall_ne_finset hu hv)
      simpa [U,τ,Equiv.swap_apply_def] using hg
    · simpa [U,τ,Equiv.swap_apply_def,hWunion] using hred.symm
    · simpa [U,τ,Equiv.swap_apply_def,hWunion] using hblue.symm
  refine ⟨τ,FinitePartitionExtension.extend U 2,extend_is_partition U 2 hUdis,?_,?_⟩
  · intro i
    exact (hUlower i).1.trans (Nat.cast_le.mpr
      (card_le_card (FinitePartitionExtension.subset_extend U 2 i)))
  · apply extended_exclusive_densities c τ U 2 α ((m : ℝ)/2) EC2Joins
      p.alpha_pos.le (by positivity) (fun i => (hUlower i).2) EC2Joins_nonempty hgood
    have hb := p.ec2_budget ((FinitePartitionExtension.outside U).card : ℝ) houtside
    rw [hV,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem QuantitativeCliqueCore.toEC2
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (q : QuantitativeCliqueCore c m h) (a : RegimeParameters m h α μ δ)
    (hV : Fintype.card V=4*m) : FiniteEC2 c m α := by
  apply finite_ec2_of_weak_clique_core c a hV q.colors q.X q.Y q.W
    q.disjointXY q.disjointXW q.disjointYW q.lowerX q.lowerY
    _ q.redXW q.blueYW q.greenW
  have hW := q.lowerW
  have hm := a.largeM
  have hWnat : 2*m+10 ≤ q.W.card+58*h := by omega
  have hWreal : 2*(m : ℝ)+10 ≤ q.W.card+58*h := by exact_mod_cast hWnat
  have hαm := mul_nonneg a.alpha_pos.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

end MatchingStability

#print axioms MatchingStability.finite_ec2_of_weak_clique_core
#print axioms MatchingStability.QuantitativeCliqueCore.toEC2
