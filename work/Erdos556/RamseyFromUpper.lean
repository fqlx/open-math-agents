import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1

/-!
The eventual upper-cycle statement implies the original Ramsey equality.
The lower-bound construction and its final cardinality argument are from
the accepted reduction R1 by @senamakel. This named interface extracts that
last argument without using any of the reduction's unproved inputs.
-/

open Filter SimpleGraph

theorem MatchingStability.ramsey_from_upper
    (hupper : ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
        (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∃ i, cycleGraph n ⊑ c i) :
    type_of% @Erdos556.erdos_556.variants.benevides_skokan_large_even := by
  filter_upwards [hupper, eventually_ge_atTop 4] with n hn hn4 hev
  have up := hn hev
  unfold multicolourRamsey
  apply le_antisymm
  · exact Nat.sInf_le up
  · refine le_csInf ⟨2 * n, up⟩ ?_
    intro N hN
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := hev
    obtain ⟨c, hc, hno⟩ :=
      OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.rc4_lower
      (r - 1) (by omega) N (by omega)
      (fun v => if v < r - 1 then 0 else if v < 2 * (r - 1) then 1 else
        if v < 3 * (r - 1) then 2 else if v < 4 * (r - 1) then 3 else v - 4 * (r - 1) + 4)
      (fun _ => rfl)
      (fun s t => if s = 6 ∨ t = 6 then 2 else
        if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else
        if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2)
      (fun _ _ => rfl)
    obtain ⟨i, hi⟩ := hN c hc
    have heq : n = 2 * (r - 1) + 2 := by omega
    rw [heq] at hi
    exact hno i hi

#print axioms MatchingStability.ramsey_from_upper
