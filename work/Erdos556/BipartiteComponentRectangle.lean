import Mathlib.Tactic

/-!
The exact two-by-two component pattern in a complete bipartite graph covered
by two colors, when both colors have multiple nontrivial components.  This
pure label lemma isolates the finite classification step from graph APIs.
Credit: @fqlx.
-/

namespace MatchingStability

theorem bipartite_component_rectangle
    {A B R C : Type*} (rA : A → R) (rB : B → R) (bA : A → C) (bB : B → C)
    (hcover : ∀ a b, rA a = rB b ∨ bA a = bB b)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (hblue₀ : bA a₀ = bB b₀) (hblue₁ : bA a₁ = bB b₁)
    (hbne : bA a₀ ≠ bA a₁)
    (hrvary : ∃ a a', rA a ≠ rA a') :
    rA a₀ ≠ rA a₁ ∧
      (∀ a, (rA a = rA a₀ ∧ bA a = bA a₀) ∨
        (rA a = rA a₁ ∧ bA a = bA a₁)) ∧
      (∀ b, (rB b = rA a₁ ∧ bB b = bA a₀) ∨
        (rB b = rA a₀ ∧ bB b = bA a₁)) := by
  classical
  have hr₀₁ : rA a₀ = rB b₁ := (hcover a₀ b₁).resolve_right
    (fun h => hbne (h.trans hblue₁.symm))
  have hr₁₀ : rA a₁ = rB b₀ := (hcover a₁ b₀).resolve_right
    (fun h => hbne (hblue₀.trans h.symm))
  have hleft : ∀ a, if bA a = bA a₀ then rA a = rA a₀ else rA a = rA a₁ := by
    intro a
    split_ifs with h
    · exact ((hcover a b₁).resolve_right
        (fun h' => hbne (h.symm.trans (h'.trans hblue₁.symm)))).trans hr₀₁.symm
    · exact ((hcover a b₀).resolve_right
        (fun h' => h (h'.trans hblue₀.symm))).trans hr₁₀.symm
  have hright : ∀ b, if bB b = bA a₀ then rB b = rA a₁ else rB b = rA a₀ := by
    intro b
    split_ifs with h
    · exact ((hcover a₁ b).resolve_right
        (fun h' => hbne (h.symm.trans h'.symm))).symm
    · exact ((hcover a₀ b).resolve_right (fun h' => h h'.symm)).symm
  have hrne : rA a₀ ≠ rA a₁ := by
    intro heq
    obtain ⟨a, a', hne⟩ := hrvary
    have ha : rA a = rA a₀ := by
      simpa [heq] using hleft a
    have ha' : rA a' = rA a₀ := by
      simpa [heq] using hleft a'
    exact hne (ha.trans ha'.symm)
  refine ⟨hrne, ?_, ?_⟩
  · intro a
    by_cases h : bA a = bA a₀
    · exact Or.inl ⟨by simpa [h] using hleft a, h⟩
    · have hr : rA a = rA a₁ := by simpa [h] using hleft a
      have hb : bA a = bB b₁ := (hcover a b₁).resolve_left
        (fun h' => hrne (hr₀₁.trans (h'.symm.trans hr)))
      exact Or.inr ⟨hr, hb.trans hblue₁.symm⟩
  · intro b
    by_cases h : bB b = bA a₀
    · exact Or.inl ⟨by simpa [h] using hright b, h⟩
    · have hr : rB b = rA a₀ := by simpa [h] using hright b
      have hb : bA a₁ = bB b := (hcover a₁ b).resolve_left
        (fun h' => hrne (hr.symm.trans h'.symm))
      exact Or.inr ⟨hr, hb.symm⟩

#print axioms bipartite_component_rectangle

end MatchingStability
