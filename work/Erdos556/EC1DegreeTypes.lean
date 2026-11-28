import EC1TerminalCertificates

/-!
Assign every nonspecial exceptional vertex to one of the four EC1 blocks.
This is the finite degree-count argument of Benevides–Skokan, Section 7,
printed page 15. Credit: @fqlx.
-/

namespace EC1TerminalCertificates

/-- Four-block degree classification. The degree table has one row per core
block and columns red, blue, green. Absence of the six special types forces
the three prescribed joins for at least one block assignment. -/
theorem regular_vertex_assignment
    (n : Fin 4 → ℕ) (d : Fin 4 → Fin 3 → ℕ)
    (hn : ∀ b, 16 ≤ n b)
    (hsum : ∀ b, d b 0 + d b 1 + d b 2 = n b)
    (hR1 : ¬ ((4≤d 0 0 ∧ 4≤d 2 0) ∨ (4≤d 1 0 ∧ 4≤d 3 0)))
    (hR2 : ¬ ((4≤d 0 0 ∧ 4≤d 3 0) ∨ (4≤d 1 0 ∧ 4≤d 2 0)))
    (hB1 : ¬ ((4≤d 0 1 ∧ 4≤d 1 1) ∨ (4≤d 2 1 ∧ 4≤d 3 1)))
    (hB2 : ¬ ((4≤d 0 1 ∧ 4≤d 3 1) ∨ (4≤d 1 1 ∧ 4≤d 2 1)))
    (hG1 : ¬ ((4≤d 0 2 ∧ 4≤d 1 2) ∨ (4≤d 2 2 ∧ 4≤d 3 2)))
    (hG2 : ¬ ((4≤d 0 2 ∧ 4≤d 2 2) ∨ (4≤d 1 2 ∧ 4≤d 3 2))) :
    ∃ j : Fin 4, ∀ b : Fin 4, b ≠ j → n b ≤ d b (pairColour j b)+12 := by
  have hn0 := hn 0
  have hn1 := hn 1
  have hn2 := hn 2
  have hn3 := hn 3
  have hs0 := hsum 0
  have hs1 := hsum 1
  have hs2 := hsum 2
  have hs3 := hsum 3
  have hred : (d 0 0≤3 ∧ d 1 0≤3) ∨ (d 2 0≤3 ∧ d 3 0≤3) := by omega
  have hblue : (d 0 1≤3 ∧ d 2 1≤3) ∨ (d 1 1≤3 ∧ d 3 1≤3) := by omega
  rcases hred with ⟨hr0,hr1⟩ | ⟨hr2,hr3⟩
  · rcases hblue with ⟨hb0,hb2⟩ | ⟨hb1,hb3⟩
    · have hg0 : 4≤d 0 2 := by omega
      have hg1 : d 1 2≤3 := by omega
      have hg2 : d 2 2≤3 := by omega
      refine ⟨3,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 2+12
        omega
      · change n 1 ≤ d 1 1+12
        omega
      · change n 2 ≤ d 2 0+12
        omega
      · exact (hb rfl).elim
    · have hg1 : 4≤d 1 2 := by omega
      have hg0 : d 0 2≤3 := by omega
      have hg3 : d 3 2≤3 := by omega
      refine ⟨2,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 1+12
        omega
      · change n 1 ≤ d 1 2+12
        omega
      · exact (hb rfl).elim
      · change n 3 ≤ d 3 0+12
        omega
  · rcases hblue with ⟨hb0,hb2⟩ | ⟨hb1,hb3⟩
    · have hg2 : 4≤d 2 2 := by omega
      have hg0 : d 0 2≤3 := by omega
      have hg3 : d 3 2≤3 := by omega
      refine ⟨1,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 0+12
        omega
      · exact (hb rfl).elim
      · change n 2 ≤ d 2 2+12
        omega
      · change n 3 ≤ d 3 1+12
        omega
    · have hg3 : 4≤d 3 2 := by omega
      have hg1 : d 1 2≤3 := by omega
      have hg2 : d 2 2≤3 := by omega
      refine ⟨0,?_⟩
      intro b hb
      fin_cases b
      · exact (hb rfl).elim
      · change n 1 ≤ d 1 0+12
        omega
      · change n 2 ≤ d 2 1+12
        omega
      · change n 3 ≤ d 3 2+12
        omega

end EC1TerminalCertificates

#print axioms EC1TerminalCertificates.regular_vertex_assignment
