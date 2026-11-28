import Mathlib.Tactic

namespace EC1Pattern

/-- Red, blue, green are 0,1,2; the four blocks are X,Y,Z,W. -/
def pairColour (a b : Fin 4) : Fin 3 :=
  if a.val / 2 = b.val / 2 then 0 else if a.val % 2 = b.val % 2 then 1 else 2

def partner (c : Fin 3) (a : Fin 4) : Fin 4 :=
  ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] c a

theorem pairColour_symm (a b : Fin 4) : pairColour a b = pairColour b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem partner_ne (c : Fin 3) (a : Fin 4) : partner c a ≠ a := by
  fin_cases c <;> fin_cases a <;> decide

theorem partner_colour (c : Fin 3) (a : Fin 4) : pairColour a (partner c a) = c := by
  fin_cases c <;> fin_cases a <;> decide

theorem partner_involution (c : Fin 3) (a : Fin 4) : partner c (partner c a) = a := by
  fin_cases c <;> fin_cases a <;> decide

theorem different_components {a b : Fin 4} {c : Fin 3}
    (hab : a ≠ b) (hc : c ≠ pairColour a b) :
    a ≠ partner c b ∧ partner c a ≠ b ∧ partner c a ≠ partner c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [pairColour, partner]

abbrev WrongPair :=
  {p : Fin 4 × Fin 4 × Fin 3 // p.1 < p.2.1 ∧ p.2.2 ≠ pairColour p.1 p.2.1}

theorem card_wrongPair : Fintype.card WrongPair = 12 := by decide

end EC1Pattern
