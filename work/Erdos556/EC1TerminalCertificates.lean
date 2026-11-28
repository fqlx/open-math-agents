import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
Finite packing certificates for the five-exception terminal case in the
Benevides–Skokan proof of the large even cycle Ramsey number.

Credit: @fqlx. The case analysis follows Benevides–Skokan, Section 7,
printed pages 18–19. The second green-exclusive edge in their sub-case 2b
is r2–Z (the repeated b2–Y in the prose is a typographical error).

Block labels are X,Y,Z,W = 0,1,2,3. Colours are red,blue,green = 0,1,2.
Exceptional labels are r1,r2,b1,b2 = 0,1,2,3. This module proves only
finite combinatorial certificates; the graph-level packing is separate.
-/

namespace EC1TerminalCertificates

open Finset

def pairColour (a b : Fin 4) : Fin 3 :=
  if a.val / 2 = b.val / 2 then 0 else if a.val % 2 = b.val % 2 then 1 else 2

def deficit (d a : Fin 4) : ℕ := if a = d then 2 else 1

def BalancedCertificate (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) : Prop :=
  ∃ (a b : Fin 4) (S T : Finset (Fin 4)),
    a ≠ b ∧ Disjoint S T ∧ S.card = deficit d a ∧ T.card = deficit d b ∧
    (∀ x ∈ S, L x b (pairColour a b)) ∧
    (∀ x ∈ T, L x a (pairColour a b))

def GreenPathCertificate (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) : Prop :=
  ∃ (a b : Fin 4) (S : Finset (Fin 4)),
    a ≠ b ∧ pairColour a b = 2 ∧ b ≠ d ∧ S.card = deficit d a + 1 ∧
    ∀ x ∈ S, ¬ L x b 0 ∧ ¬ L x b 1

def R1 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 0 ∧ L x 2 0) ∨ (L x 1 0 ∧ L x 3 0)

def R2 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 0 ∧ L x 3 0) ∨ (L x 1 0 ∧ L x 2 0)

def B1 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 1 ∧ L x 1 1) ∨ (L x 2 1 ∧ L x 3 1)

def B2 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 1 ∧ L x 3 1) ∨ (L x 1 1 ∧ L x 2 1)

private theorem balanced_one_one
    {d a b x y : Fin 4} {L : Fin 4 → Fin 4 → Fin 3 → Prop}
    (hab : a ≠ b) (ha : a ≠ d) (hb : b ≠ d) (hxy : x ≠ y)
    (hx : L x b (pairColour a b)) (hy : L y a (pairColour a b)) :
    BalancedCertificate d L := by
  refine ⟨a,b,{x},{y},hab,?_,?_,?_,?_,?_⟩
  · simpa using hxy
  · simp [deficit,ha]
  · simp [deficit,hb]
  · simpa using hx
  · simpa using hy

private theorem balanced_two_one
    {d b x y z : Fin 4} {L : Fin 4 → Fin 4 → Fin 3 → Prop}
    (hdb : d ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : L x b (pairColour d b)) (hy : L y b (pairColour d b))
    (hz : L z d (pairColour d b)) : BalancedCertificate d L := by
  refine ⟨d,b,{x,y},{z},hdb,?_,?_,?_,?_,?_⟩
  · simp [Ne.symm hxz,Ne.symm hyz]
  · simp [deficit,hxy]
  · simp [deficit,Ne.symm hdb]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy
  · simpa using hz

/-- The sixteen final arrangements all admit either a balanced packing or a
green path packing. Only the four forbidden duplicate types used by the proof
are required; no additional graph hypothesis is hidden in this certificate. -/
theorem five_exception_certificate
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (hcover : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (hr1x : L 0 0 0) (hr1z : L 0 2 0)
    (hr2x : L 1 0 0) (hr2w : L 1 3 0)
    (hb1 : B1 L 2) (hb2 : B2 L 3)
    (hr2not : ¬ R1 L 1) (hr1not : ¬ R2 L 0)
    (hb2not : ¬ B1 L 3) (hb1not : ¬ B2 L 2) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  classical
  by_cases hbal : BalancedCertificate d L
  · exact Or.inl hbal
  right
  have hd2or3 : d = 2 ∨ d = 3 := by
    fin_cases d
    · exact (hbal (balanced_one_one (a:=2) (b:=3) (x:=1) (y:=0)
        (by decide) (by decide) (by decide) (by decide) hr2w hr1z)).elim
    · exact (hbal (balanced_one_one (a:=2) (b:=3) (x:=1) (y:=0)
        (by decide) (by decide) (by decide) (by decide) hr2w hr1z)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb1 with ⟨hb1x,hb1y⟩ | ⟨hb1z,hb1w⟩
  · rcases hb2 with ⟨hb2x,hb2w⟩ | ⟨hb2y,hb2z⟩
    · -- Case B.
      have hd : d = 3 := by
        rcases hd2or3 with rfl | hd
        · exact (hbal (balanced_one_one (a:=1) (b:=3) (x:=3) (y:=2)
            (by decide) (by decide) (by decide) (by decide) hb2w hb1y)).elim
        · exact hd
      subst d
      have hb2yR : ¬ L 3 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=3) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hb2yB : ¬ L 3 1 1 := fun h => hb2not (Or.inl ⟨hb2x,h⟩)
      have hr2zR : ¬ L 1 2 0 := fun h => hr2not (Or.inl ⟨hr2x,h⟩)
      have hr2zB : ¬ L 1 2 1 := fun h => hbal
        (balanced_one_one (a:=0) (b:=2) (x:=1) (y:=3)
          (by decide) (by decide) (by decide) (by decide) h hb2x)
      have hb2yG : L 3 1 2 := (hcover 3 1).resolve_left hb2yR |>.resolve_left hb2yB
      have hr2zG : L 1 2 2 := (hcover 1 2).resolve_left hr2zR |>.resolve_left hr2zB
      exact (hbal (balanced_one_one (a:=1) (b:=2) (x:=1) (y:=3)
        (by decide) (by decide) (by decide) (by decide) hr2zG hb2yG)).elim
    · -- Case A.
      have hd : d = 2 := by
        rcases hd2or3 with hd | rfl
        · exact hd
        · exact (hbal (balanced_one_one (a:=0) (b:=2) (x:=3) (y:=2)
            (by decide) (by decide) (by decide) (by decide) hb2z hb1x)).elim
      subst d
      have hb1wR : ¬ L 2 3 0 := fun h => hbal
        (balanced_two_one (b:=3) (x:=2) (y:=1) (z:=0)
          (by decide) (by decide) (by decide) (by decide) h hr2w hr1z)
      have hb2wR : ¬ L 3 3 0 := fun h => hbal
        (balanced_two_one (b:=3) (x:=3) (y:=1) (z:=0)
          (by decide) (by decide) (by decide) (by decide) h hr2w hr1z)
      have hb1wB : ¬ L 2 3 1 := fun h => hb1not (Or.inl ⟨hb1x,h⟩)
      have hb2wB : ¬ L 3 3 1 := fun h => hb2not (Or.inr ⟨hb2z,h⟩)
      refine ⟨0,3,{2,3},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hb1wR,hb1wB⟩
      · exact ⟨hb2wR,hb2wB⟩
  · rcases hb2 with ⟨hb2x,hb2w⟩ | ⟨hb2y,hb2z⟩
    · -- Case C.
      have hd : d = 2 := by
        rcases hd2or3 with hd | rfl
        · exact hd
        · exact (hbal (balanced_one_one (a:=0) (b:=2) (x:=2) (y:=3)
            (by decide) (by decide) (by decide) (by decide) hb1z hb2x)).elim
      subst d
      have hb1yR : ¬ L 2 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=2) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hb2yR : ¬ L 3 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=3) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hr1yR : ¬ L 0 1 0 := fun h => hr1not (Or.inr ⟨h,hr1z⟩)
      have hb1yB : ¬ L 2 1 1 := fun h => hb1not (Or.inr ⟨h,hb1z⟩)
      have hb2yB : ¬ L 3 1 1 := fun h => hb2not (Or.inl ⟨hb2x,h⟩)
      have hr1yB : ¬ L 0 1 1 := fun h => hbal
        (balanced_one_one (a:=1) (b:=3) (x:=3) (y:=0)
          (by decide) (by decide) (by decide) (by decide) hb2w h)
      refine ⟨2,1,{2,3,0},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hb1yR,hb1yB⟩
      · exact ⟨hb2yR,hb2yB⟩
      · exact ⟨hr1yR,hr1yB⟩
    · -- Case D.
      have hd : d = 3 := by
        rcases hd2or3 with rfl | hd
        · exact (hbal (balanced_one_one (a:=1) (b:=3) (x:=2) (y:=3)
            (by decide) (by decide) (by decide) (by decide) hb1w hb2y)).elim
        · exact hd
      subst d
      have hb1yR : ¬ L 2 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=2) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hr1yR : ¬ L 0 1 0 := fun h => hr1not (Or.inr ⟨h,hr1z⟩)
      have hb1yB : ¬ L 2 1 1 := fun h => hb1not (Or.inr ⟨h,hb1z⟩)
      have hr1yB : ¬ L 0 1 1 := fun h => hbal
        (balanced_two_one (b:=1) (x:=0) (y:=3) (z:=2)
          (by decide) (by decide) (by decide) (by decide) h hb2y hb1w)
      refine ⟨2,1,{2,0},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hb1yR,hb1yB⟩
      · exact ⟨hr1yR,hr1yB⟩

end EC1TerminalCertificates

#print axioms EC1TerminalCertificates.five_exception_certificate
