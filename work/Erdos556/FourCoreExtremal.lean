import FourBlockExtremalGeometry
import FiniteRegimeArithmetic
import StripCliqueExclusive

/-!
The balanced and intermediate-size regimes of an exclusive four-class core,
and the exclusive clique obtained in the small-class regime.
Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability
namespace QuantitativeFourBlockCore

variable {V : Type*} [Fintype V] [DecidableEq V]
  {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}

theorem W_lower_real (p : QuantitativeFourBlockCore c m h) (hm : 4 * h ≤ m) :
    (m : ℝ) - 4 * h ≤ p.W.card := by
  have hzw := p.cardZW
  have ho := p.orderedZW
  have hn : m ≤ p.W.card + 4 * h := by omega
  have hr : (m : ℝ) ≤ (p.W.card : ℝ) + 4 * h := by exact_mod_cast hn
  linarith

theorem toEC1 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hZ : (1 - α / 100) * m ≤ (p.Z.card : ℝ)) : FiniteEC1 c m α := by
  have hm4 : 4 * h ≤ m := by have hh := a.largeM; omega
  have hx := a.balanced_lower_of_near_m (p.X.card : ℝ) (by
    have hh := a.cast_lower p.X.card p.lowerX
    linarith)
  have hy := a.balanced_lower_of_near_m (p.Y.card : ℝ) (by
    have hh := a.cast_lower p.Y.card p.lowerY
    linarith)
  have hw := a.balanced_lower_of_near_m (p.W.card : ℝ) (by
    have hh := p.W_lower_real hm4
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg a.alpha_pos.le hm0
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small hm0
  have hz : (1 - α) * m ≤ (p.Z.card : ℝ) ∧ (m : ℝ) / 2 ≤ p.Z.card := by
    constructor <;> nlinarith
  have hsizes : ∀ i, (1 - α) * m ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact hx.1
    · exact hz.1
    · exact hy.1
    · exact hw.1
  have hcores : ∀ i, (m : ℝ) / 2 ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact hx.2
    · exact hz.2
    · exact hy.2
    · exact hw.2
  let T := FinitePartitionExtension.extend p.ec1Blocks 3
  refine ⟨p.colors,T,extend_is_partition _ _ p.ec1Blocks_disjoint,?_,?_⟩
  · intro i
    exact (hsizes i).trans (Nat.cast_le.mpr (card_le_card
      (FinitePartitionExtension.subset_extend p.ec1Blocks 3 i)))
  · apply extended_exclusive_densities c p.colors p.ec1Blocks 3 α ((m : ℝ) / 2)
      EC1Joins a.alpha_pos.le (by positivity) hcores EC1Joins_nonempty p.ec1Blocks_good
    rw [p.ec1Blocks_outside_card hV hm4,hV]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec1_budget]

theorem toStrongEC3 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hZlower : α / 100 * m ≤ (p.Z.card : ℝ))
    (hZupper : (p.Z.card : ℝ) ≤ (1 - α / 100) * m) :
    StrongFiniteEC3 c m μ δ := by
  have hm4 : 4 * h ≤ m := by have hh := a.largeM; omega
  have hO := p.ec3Blocks_outside_card hV hm4
  let T := FinitePartitionExtension.extend p.ec3Blocks 0
  have hT0 : (T 0).card = p.W.card + 16 * h := by
    change (FinitePartitionExtension.extend p.ec3Blocks 0 0).card = _
    rw [FinitePartitionExtension.extend_card,hO]
    simp [ec3Blocks]
  have hT1 : (T 1).card = p.X.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hT2 : (T 2).card = p.Y.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hT3 : (T 3).card = p.Z.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hADnat : (T 0).card + (T 3).card = 2 * m + 8 * h := by
    have hh := p.cardZW
    omega
  have hAD : ((T 0).card : ℝ) + (T 3).card = 2 * m + 8 * h := by exact_mod_cast hADnat
  have hXl := a.cast_lower p.X.card p.lowerX
  have hYl := a.cast_lower p.Y.card p.lowerY
  have hXu := a.cast_upper p.X.card p.upperX
  have hYu := a.cast_upper p.Y.card p.upperY
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hμm := mul_nonneg a.mu_pos.le hm0
  have hhalf := mul_le_mul_of_nonneg_right a.mu_le_half hm0
  have hsmall := a.hMu
  have hWl := p.W_lower_real hm4
  have hgap := a.tau_gap
  have hcores : ∀ i, μ * m ≤ ((p.ec3Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · change μ * m ≤ (p.W.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.X.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Y.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Z.card : ℝ)
      nlinarith
  refine ⟨p.ec3Colors,T,extend_is_partition _ _ p.ec3Blocks_disjoint,?_,?_⟩
  · exact a.strong_ec3_numeric _ _ _ _ hAD
      (by simpa [hT1] using hXl) (by simpa [hT2] using hYl)
      (by simpa [hT1] using hXu) (by simpa [hT2] using hYu)
      (by simpa [hT3] using hZlower) (by simpa [hT3] using hZupper)
  · apply extended_exclusive_densities c p.ec3Colors p.ec3Blocks 0 δ (μ * m)
      EC1Joins a.delta_pos.le hμm hcores EC1Joins_nonempty p.ec3Blocks_good
    rw [hO,hV]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec3_budget]

theorem smallZ_exclusive_clique (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h))
    (hZ : (p.Z.card : ℝ) ≤ α / 100 * m) :
    ∃ W' : Finset V, W' ⊆ p.W ∧
      (2 - α / 100) * m - 58 * h ≤ (W'.card : ℝ) ∧
      ∀ u ∈ W', ∀ v ∈ W', u ≠ v → Exclusive c (p.colors 2) u v := by
  have hlarge := a.largeM
  have hposH := a.positiveH
  have hm4 : 4 * h ≤ m := by omega
  have hxy := p.lowerX
  have hyy := p.lowerY
  have hxup := p.upperX
  have hyup := p.upperY
  have hXl := a.cast_lower p.X.card p.lowerX
  have hYl := a.cast_lower p.Y.card p.lowerY
  have hsumNat : p.Z.card + p.W.card + 8 * h = 2 * m := by
    have hh := p.cardZW
    omega
  have hsum : (p.Z.card : ℝ) + p.W.card + 8 * h = 2 * m := by exact_mod_cast hsumNat
  have hlargeR : 1000 * (h : ℝ) ≤ m := by exact_mod_cast hlarge
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small hm0
  have hcapX : 2 * (m + h) ≤ p.W.card + p.X.card := by
    have hr : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.X.card := by nlinarith
    exact_mod_cast hr
  have hcapY : 2 * (m + h) ≤ p.W.card + p.Y.card := by
    have hr : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.Y.card := by nlinarith
    exact_mod_cast hr
  have hpermCover : ∀ u ∈ p.W, ∀ v ∈ p.W, u ≠ v →
      (c (p.colors 0)).Adj u v ∨ (c (p.colors 1)).Adj u v ∨ (c (p.colors 2)).Adj u v := by
    intro u _ v _ huv
    obtain ⟨k,hk⟩ := hcover u v huv
    obtain ⟨i,hi⟩ : ∃ i, (c (p.colors i)).Adj u v :=
      ⟨p.colors.symm k,by simpa using hk⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨W',hW'W,hloss,hclique⟩ := strip_clique_cleanup_exclusive
    (c (p.colors 0)) (c (p.colors 1)) (c (p.colors 2)) p.Y p.X p.W (m + h)
    (p.disjointSides.mono subset_union_right subset_union_right)
    (p.disjointSides.mono subset_union_left subset_union_right)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) hcapY hcapX
    (fun y hy w hw => (p.redYW y hy w hw).1)
    (fun x hx w hw => (p.blueXW x hx w hw).1)
    hpermCover (hno (p.colors 0)) (hno (p.colors 1))
  have hlose : p.W.card ≤ W'.card + 40 * h := by omega
  have hloseR : (p.W.card : ℝ) ≤ (W'.card : ℝ) + 40 * h := by exact_mod_cast hlose
  refine ⟨W',hW'W,by nlinarith,?_⟩
  intro u hu v hv huv
  have hc := hclique hu hv huv
  apply (exclusive_permuted_iff c p.colors 2 u v).mp
  apply (exclusive_two_iff (fun i => c (p.colors i)) u v).mpr
  exact ⟨hc.1,fun hr => hc.2 (Or.inl hr),fun hb => hc.2 (Or.inr hb)⟩

end QuantitativeFourBlockCore

#print axioms QuantitativeFourBlockCore.toEC1
#print axioms QuantitativeFourBlockCore.toStrongEC3
#print axioms QuantitativeFourBlockCore.smallZ_exclusive_clique

end MatchingStability
