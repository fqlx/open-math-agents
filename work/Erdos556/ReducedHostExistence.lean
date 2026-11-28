import HostReducedData
import ReducedCoreClassification
import ReducedDegreeRounding
import IndexedCommonRegularity
import ConnectedMatchingEmbedding

/-!
Regularity, cycle embedding, and quantitative completion produce the exact
finite data needed by the host extremal transfer. Credit: @fqlx.
The common regularity and embedding source attributions are retained in the
imported modules and in the final flattened submission.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem eventual_reduced_host_dichotomy
    (α μ δ θ d : ℝ) (p : TransferParameters α μ δ θ d) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * M)),
      ∀ [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c →
      (∃ k, cycleGraph (2 * M) ⊑ c k) ∨
        Nonempty (HostReducedData M c α μ δ θ d) := by
  classical
  have hθ := p.theta_pos
  have hθsmall := p.theta_small
  obtain ⟨η,hη,hembed⟩ := connected_matching_cycle_embedding d (θ / 4) p.d_pos
    (by positivity) (by linarith)
  choose m₀ hm₀ using hembed
  let ε : ℝ := min (η / 2)
    (min ((θ / (8 * 2000001)) ^ 2 / 2) (min (θ / 2) 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : 2 * ε ≤ η := by
    have hh : ε ≤ η / 2 := min_le_left _ _
    linarith
  have hεsquare : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2 := by
    have hh : ε ≤ (θ / (8 * 2000001)) ^ 2 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεθ : 2 * ε ≤ θ := by
    have hh : ε ≤ θ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεone : ε ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let l := Nat.ceil (8 * (2000001 + 3 : ℝ) / θ)
  obtain ⟨B,hB⟩ := CommonRegularity.indexed_simultaneous_equipartition ε hε hεone l
  let w₀ := max 1 ((range (B + 1)).sup m₀)
  let M₀ := max 2 (max B (max (B * w₀) (Nat.ceil ((B : ℝ) / θ))))
  refine ⟨M₀,?_⟩
  intro M hM c _ hc
  have hMtwo : 2 ≤ M := (le_max_left _ _).trans hM
  have hMB : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMprod : B * w₀ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMceil : Nat.ceil ((B : ℝ) / θ) ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨t,htpos,hlt,htB,parts,hdis,hcover,hparts,hpartsne,bad,_,hbad,hgood⟩ :=
    hB (4 * M) (by omega) c hc
  let w := 4 * M / t
  have htpositive : 0 < t := by omega
  have hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t := by
    have hl : 8 * (2000001 + 3 : ℝ) / θ ≤ (l : ℝ) := Nat.le_ceil _
    have hlt' : (l : ℝ) ≤ t := by exact_mod_cast hlt
    have hh := (div_le_iff₀ hθ).mp (hl.trans hlt')
    nlinarith
  have htmargin : 16 ≤ θ * t := by linarith
  have hround : 4 * (t : ℝ) ≤ θ * (4 * M) := by
    have hmc : (B : ℝ) / θ ≤ M :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hMceil)
    have hh := (div_le_iff₀ hθ).mp hmc
    have htB' : (t : ℝ) ≤ B := by exact_mod_cast htB
    nlinarith
  have hw₀ : 1 ≤ w₀ := le_max_left _ _
  have hm₀t : m₀ t ≤ w₀ :=
    (le_sup (f := m₀) (mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hwlarge : w₀ ≤ w := by
    apply (Nat.le_div_iff_mul_le htpositive).mpr
    have hprod : w₀ * t ≤ B * w₀ := by nlinarith
    exact hprod.trans (by omega)
  have hwpos : 1 ≤ w := hw₀.trans hwlarge
  have hwt : w * t ≤ 4 * M := Nat.div_mul_le_self _ _
  let R := ReducedMulticoloring.graph c parts (2 * ε) d
  have hmissing : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (R k).Adj u v)).card ≤ bad.card :=
    ReducedMulticoloring.missing_sum_le_bad c parts (2 * ε) d p.d_le_third bad hgood
  let D := Nat.ceil (θ * t / (8 * 2000001))
  obtain ⟨hloss,_,hsquare⟩ := reduced_degree_rounding θ ε t bad.card hθ hlarge hεsquare hbad
  change (2000001 * D + 3 : ℝ) ≤ θ * t at hloss
  change bad.card ≤ D * D at hsquare
  let s := t / 4 + Nat.ceil (θ * t)
  have hnum := StabilityNumerics.matching_threshold_embeds (4 * M) t θ hθ
    (by linarith) htmargin (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hround)
  have hs : 1 ≤ s := hnum.1
  have hlength : ((2 * M : ℕ) : ℝ) ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
    have hh := hnum.2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    convert hh using 1 <;> ring
  by_cases hcycle : ∃ k, cycleGraph (2 * M) ⊑ c k
  · exact Or.inl hcycle
  have hno (k : Fin 3) : ¬ HasCM (R k) s := by
    rintro ⟨F,hF,hFcard,hFreach⟩
    apply hcycle
    refine ⟨k,hm₀ t (4 * M) (2 * M) w s (c k) parts (R k) F
      ⟨M,by omega⟩ (by omega) hs (hm₀t.trans hwlarge) hlength hdis hparts ?_ hF hFcard hFreach⟩
    intro u v huv
    exact ⟨(huv.2.1 k).mono hεη,huv.2.2⟩
  obtain ⟨m,h,f,C,hh,hm,hmlower,htloss,hhupper,hpres,hCno,hCcover,_⟩ :=
    nearly_complete_core_classification t D θ hθ hθsmall htmargin hloss R hno
      (hmissing.trans hsquare)
  have hmt : 4 * m ≤ t := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hcoreloss : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t := by
    rw [Nat.cast_sub hmt]
    push_cast
    linarith
  have hirreg : (bad.card : ℝ) ≤ θ * (t : ℝ) ^ 2 :=
    hbad.trans (mul_le_mul_of_nonneg_right hεθ (sq_nonneg _))
  have halt := quantitative_finite_stability_of_noCM C (p.regime hh hm hhupper)
    (Fintype.card_fin _) hCcover hCno
  exact Or.inr ⟨{
    t := t
    t_pos := htpos
    w := w
    w_pos := hwpos
    epsilon := ε
    parts := parts
    parts_disjoint := hdis
    parts_cover := hcover
    parts_size := hparts
    parts_nonempty := hpartsne
    weight_bound := hwt
    host_rounding := hround
    irregular := bad
    irregular_card := hirreg
    regular := fun u v huv hbad => (hgood u v huv hbad).1
    m := m
    m_lower := hmlower
    core_embedding := f
    core_colors := C
    core_loss := hcoreloss
    preserves := hpres
    alternatives := halt }⟩

end MatchingStability

#print axioms MatchingStability.eventual_reduced_host_dichotomy
