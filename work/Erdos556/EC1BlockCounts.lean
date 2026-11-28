import EC1FiniteTypes

namespace EC1TerminalCertificates

/-- Four blocks below size `m` on `4m-f` vertices have one of the three
terminal deficit patterns, provided at most six vertices are excluded. -/
theorem terminal_block_sizes
    (n : Fin 4 → ℕ) (m f : ℕ)
    (hmax : ∀ i, n i < m)
    (hsum : n 0+n 1+n 2+n 3+f=4*m) (hf : f ≤ 6) :
    (f=4 ∧ ∀ i, n i+1=m) ∨
    (f=5 ∧ ∃ d : Fin 4, ∀ i, n i+deficit d i=m) ∨ f=6 := by
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  have h3 := hmax 3
  by_cases h6 : f=6
  · exact Or.inr (Or.inr h6)
  by_cases h4 : f=4
  · refine Or.inl ⟨h4,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  have h5 : f=5 := by omega
  refine Or.inr (Or.inl ⟨h5,?_⟩)
  have hd : n 0+2=m ∨ n 1+2=m ∨ n 2+2=m ∨ n 3+2=m := by omega
  rcases hd with hd | hd | hd | hd
  · refine ⟨0,?_⟩
    intro i
    fin_cases i
    · change n 0+2=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  · refine ⟨1,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+2=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  · refine ⟨2,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+2=m; omega
    · change n 3+1=m; omega
  · refine ⟨3,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+2=m; omega

/-- Every permutation of the three matching colours of K4 lifts to a
permutation of the four core blocks. -/
theorem colour_permutation_lifts :
    ∀ σ : Equiv.Perm (Fin 3), ∃ π : Equiv.Perm (Fin 4),
      ∀ a b : Fin 4, a ≠ b → pairColour (π a) (π b)=σ (pairColour a b) := by
  decide

end EC1TerminalCertificates

#print axioms EC1TerminalCertificates.terminal_block_sizes
#print axioms EC1TerminalCertificates.colour_permutation_lifts
