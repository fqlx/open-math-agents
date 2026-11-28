import CommonRegularity

/-!
The reduced graph retains every sufficiently dense color on each jointly
regular pair. Keeping all such colors is necessary for the later exclusivity
argument. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace ReducedMulticoloring

variable {V I : Type*} [DecidableEq V]

def graph (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) : SimpleGraph I where
  Adj u v := u ≠ v ∧ (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
    d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, fun j => (h.2.1 j).symm, ?_⟩
    simpa only [SimpleGraph.edgeDensity_comm] using h.2.2⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

noncomputable instance graphDecidable
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) :
    DecidableRel (graph c parts η d k).Adj := Classical.decRel _

theorem graph_adj (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) (u v : I) :
    (graph c parts η d k).Adj u v ↔ u ≠ v ∧
      (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
      d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := Iff.rfl

theorem edge_of_good_pair
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (hd : d ≤ 1 / 3)
    {u v : I} (hne : u ≠ v)
    (hregular : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (hdense : ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity (parts u) (parts v)) :
    ∃ j, (graph c parts η d j).Adj u v := by
  obtain ⟨j,hj⟩ := hdense
  refine ⟨j,hne,hregular,hd.trans ?_⟩
  have hj' : ((1 / 3 : ℚ) : ℝ) ≤
      ((c j).edgeDensity (parts u) (parts v) : ℝ) := by exact_mod_cast hj
  norm_num at hj'
  exact hj'

theorem missing_degree_sum_eq [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph I) [∀ k, DecidableRel (c k).Adj] :
    (univ.filter (fun e : I × I => e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2)).card =
      ∑ u : I, (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

theorem missing_sum_le_bad [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (hd : d ≤ 1 / 3)
    (bad : Finset (I × I))
    (hgood : ∀ u v, u ≠ v → (u,v) ∉ bad →
      (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
      ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity (parts u) (parts v)) :
    (∑ u : I, (univ.filter (fun v => u ≠ v ∧
      ∀ k, ¬ (graph c parts η d k).Adj u v)).card) ≤ bad.card := by
  classical
  rw [← missing_degree_sum_eq]
  apply card_le_card
  intro e he
  obtain ⟨_,hne,hno⟩ := mem_filter.mp he
  by_contra hbad
  obtain ⟨hr,hdense⟩ := hgood e.1 e.2 hne hbad
  obtain ⟨k,hk⟩ := edge_of_good_pair c parts η d hd hne hr hdense
  exact hno k hk

/-- All missing reduced pairs belong to the one exceptional set supplied by
simultaneous regularity. This is a count of ordered pairs. -/
theorem missing_pairs_le
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    {A : Finset V} (P : Finpartition A) (η d : ℝ) (hd : d ≤ 1 / 3)
    (bad : Finset (Finset V × Finset V))
    (hgood : ∀ x ∈ P.parts.offDiag, x ∉ bad →
      (∀ j, (c j).IsUniform η x.1 x.2) ∧
      ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity x.1 x.2) :
    let R := graph c (fun U : P.parts => (U : Finset V)) η d
    (univ.filter (fun e : P.parts × P.parts =>
      e.1 ≠ e.2 ∧ ∀ k, ¬ (R k).Adj e.1 e.2)).card ≤ bad.card := by
  classical
  dsimp only
  apply card_le_card_of_injOn (fun e => ((e.1 : Finset V), (e.2 : Finset V)))
  · intro e he
    obtain ⟨_,hne,hno⟩ := mem_filter.mp he
    by_contra hb
    have hp : ((e.1 : Finset V), (e.2 : Finset V)) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨e.1.property,e.2.property,
        fun h => hne (Subtype.ext h)⟩
    obtain ⟨hr,hdense⟩ := hgood _ hp hb
    obtain ⟨k,hk⟩ := edge_of_good_pair c (fun U : P.parts => (U : Finset V))
      η d hd hne hr hdense
    exact hno k hk
  · intro e _ f _ hef
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hef))
      (Subtype.ext (congrArg Prod.snd hef))

theorem jointly_regular_missing_sum
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    {A : Finset V} (P : Finpartition A) (ε d : ℝ) (hd : d ≤ 1 / 3)
    (h₀ : P.IsUniform (c 0) ε) (h₁ : P.IsUniform (c 1) ε) :
    let R := graph c (fun U : P.parts => (U : Finset V)) (2 * ε) d
    ((∑ U : P.parts,
      (univ.filter (fun W => U ≠ W ∧ ∀ k, ¬ (R k).Adj U W)).card : ℕ) : ℝ) ≤
      (P.parts.offDiag.card : ℝ) * (2 * ε) := by
  classical
  dsimp only
  obtain ⟨bad,_,hbad,hgood⟩ := CommonRegularity.joint_pairs c hc P h₀ h₁
  have hcount := missing_pairs_le c P (2 * ε) d hd bad hgood
  dsimp only at hcount
  rw [missing_degree_sum_eq] at hcount
  exact (Nat.cast_le.mpr hcount).trans hbad

/-- If no other color occurs on a jointly regular reduced pair, the host
pair has density at least 1−2d in the remaining color. -/
theorem exclusive_density
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3)
    {u v : I} (hne : u ≠ v) (hu : (parts u).Nonempty) (hv : (parts v).Nonempty)
    (hdis : Disjoint (parts u) (parts v))
    (hregular : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (hother : ∀ j, j ≠ k → ¬ (graph c parts η d j).Adj u v) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  have hsmall (j : Fin 3) (hj : j ≠ k) :
      ((c j).edgeDensity (parts u) (parts v) : ℝ) < d := by
    by_contra! h
    exact hother j hj ⟨hne,hregular,h⟩
  have hsum : ((c 0).edgeDensity (parts u) (parts v) : ℝ) +
      (c 1).edgeDensity (parts u) (parts v) +
      (c 2).edgeDensity (parts u) (parts v) = 1 := by
    exact_mod_cast CommonRegularity.density_sum c hc hu hv hdis
  fin_cases k
  · change 1 - 2 * d ≤ ((c 0).edgeDensity (parts u) (parts v) : ℝ)
    have h₁ := hsmall 1 (by decide)
    have h₂ := hsmall 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 1).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := hsmall 0 (by decide)
    have h₂ := hsmall 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 2).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := hsmall 0 (by decide)
    have h₁ := hsmall 1 (by decide)
    linarith

end ReducedMulticoloring

#print axioms ReducedMulticoloring.jointly_regular_missing_sum
#print axioms ReducedMulticoloring.exclusive_density
#print axioms ReducedMulticoloring.missing_sum_le_bad
