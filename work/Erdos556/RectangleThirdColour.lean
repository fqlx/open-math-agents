import ConnectedMatchingBridges

/-!
Forcing the third colour on the two remaining joins of a two-colour rectangle.
Every forbidden extra edge would connect two disjoint complete-join matchings.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem rectangle_third_colour
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (s : ℕ)
    (hXY : Disjoint X Y) (hZW : Disjoint Z W)
    (hSides : Disjoint (X ∪ Y) (Z ∪ W))
    (hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (hRsize : s ≤ min X.card Z.card + min Y.card W.card)
    (hBsize : s ≤ min X.card W.card + min Y.card Z.card)
    (hcover : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  have hXZ : Disjoint X Z := hSides.mono Finset.subset_union_left Finset.subset_union_left
  have hXW : Disjoint X W := hSides.mono Finset.subset_union_left Finset.subset_union_right
  have hYZ : Disjoint Y Z := hSides.mono Finset.subset_union_right Finset.subset_union_left
  have hYW : Disjoint Y W := hSides.mono Finset.subset_union_right Finset.subset_union_right
  have hRedRegions : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXW hu hu'
    · exact Finset.disjoint_left.mp hYZ hu' hu
    · exact Finset.disjoint_left.mp hZW hu hu'
  have hBlueRegions : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXZ hu hu'
    · exact Finset.disjoint_left.mp hYW hu' hu
    · exact Finset.disjoint_left.mp hZW hu' hu
  have hNoRed : ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro u hu v hv huv
    obtain ⟨M,hM,hcard,hcon⟩ := HasCM.of_bridged_complete_joins R X Z Y W
      (min X.card Z.card) (min Y.card W.card) hXZ hYW hRedRegions
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      hRXZ hRYW u v hu hv huv
    exact hnoR ⟨M,hM,by omega,hcon⟩
  have hNoBlue : ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro u hu v hv huv
    obtain ⟨M,hM,hcard,hcon⟩ := HasCM.of_bridged_complete_joins B X W Y Z
      (min X.card W.card) (min Y.card Z.card) hXW hYZ hBlueRegions
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      hBXW hBYZ u v hu hv huv
    exact hnoB ⟨M,hM,by omega,hcon⟩
  constructor
  · intro x hx y hy
    have hr := hNoRed x (Or.inl hx) y (Or.inl hy)
    have hb := hNoBlue x (Or.inl hx) y (Or.inl hy)
    have hne : x ≠ y := fun he => Finset.disjoint_left.mp hXY hx (he.symm ▸ hy)
    exact ⟨((hcover x y hne).resolve_left hr).resolve_left hb,hr,hb⟩
  · intro z hz w hw
    have hr := hNoRed z (Or.inr hz) w (Or.inr hw)
    have hb : ¬ B.Adj z w := fun h => hNoBlue w (Or.inr hw) z (Or.inr hz) h.symm
    have hne : z ≠ w := fun he => Finset.disjoint_left.mp hZW hz (he.symm ▸ hw)
    exact ⟨((hcover z w hne).resolve_left hr).resolve_left hb,hr,hb⟩

theorem rectangle_third_colour_quantitative
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXY : Disjoint X Y) (hZW : Disjoint Z W)
    (hSides : Disjoint (X ∪ Y) (Z ∪ W))
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hZWcard : Z.card + W.card = 2 * (m - 4 * h))
    (hZWorder : Z.card ≤ W.card) (hZlower : 10 * h - 1 ≤ Z.card)
    (hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (hcover : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R (m + h)) (hnoB : ¬ HasCM B (m + h)) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  apply rectangle_third_colour R B G X Y Z W (m + h) hXY hZW hSides
    hRXZ hRYW hBXW hBYZ ?_ ?_ hcover hnoR hnoB <;> omega

#print axioms rectangle_third_colour
#print axioms rectangle_third_colour_quantitative

end MatchingStability
