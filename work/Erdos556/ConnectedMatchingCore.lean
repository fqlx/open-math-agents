import BipartiteExactClassification

/-!
The four-block conclusion used in the finite connected-matching induction.
Its vertices need not exhaust the ambient type, so it can be transported
from an induced subgraph and then augmented by an outside vertex.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

structure FourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardX : X.card = m
  cardY : Y.card = m
  cardZ : Z.card ≤ m
  cardZW : Z.card + W.card = 2 * m + 1
  redXZ : ∀ x ∈ X, ∀ z ∈ Z, (c (colors 0)).Adj x z
  redYW : ∀ y ∈ Y, ∀ w ∈ W, (c (colors 0)).Adj y w
  blueXW : ∀ x ∈ X, ∀ w ∈ W, (c (colors 1)).Adj x w
  blueYZ : ∀ y ∈ Y, ∀ z ∈ Z, (c (colors 1)).Adj y z
  greenZW : ∀ z ∈ Z, ∀ w ∈ W, (c (colors 2)).Adj z w
  greenXY : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, (c (colors 2)).Adj x y
  greenW : m + 2 ≤ W.card → (c (colors 2)).IsClique (W : Set V)

theorem FourBlockCore.card_union
    {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) : ((p.X ∪ p.Y) ∪ (p.Z ∪ p.W)).card = 4 * m + 1 := by
  rw [Finset.card_union_of_disjoint p.disjointSides,
    Finset.card_union_of_disjoint p.disjointXY, Finset.card_union_of_disjoint p.disjointZW,
    p.cardX, p.cardY, p.cardZW]
  omega

theorem FourBlockCore.exists_outside
    {V : Type*} [Fintype V] [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) (hsize : 4 * m + 1 < Fintype.card V) :
    ∃ v : V, v ∉ (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) := by
  by_contra! h
  have heq : (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  have hh := p.card_union
  rw [heq, Finset.card_univ] at hh
  omega

def FourBlockCore.map
    {V U : Type*} [DecidableEq V] [DecidableEq U]
    {c : Fin 3 → SimpleGraph V} {d : Fin 3 → SimpleGraph U} {m : ℕ}
    (p : FourBlockCore c m) (f : V ↪ U)
    (hmap : ∀ k u v, (c k).Adj u v → (d k).Adj (f u) (f v)) : FourBlockCore d m where
  colors := p.colors
  X := p.X.map f
  Y := p.Y.map f
  Z := p.Z.map f
  W := p.W.map f
  disjointXY := (Finset.disjoint_map f).mpr p.disjointXY
  disjointZW := (Finset.disjoint_map f).mpr p.disjointZW
  disjointSides := by
    rw [← Finset.map_union, ← Finset.map_union]
    exact (Finset.disjoint_map f).mpr p.disjointSides
  cardX := by simpa using p.cardX
  cardY := by simpa using p.cardY
  cardZ := by simpa using p.cardZ
  cardZW := by simpa using p.cardZW
  redXZ := by
    intro x hx z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    exact hmap _ _ _ (p.redXZ a ha b hb)
  redYW := by
    intro y hy w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.redYW a ha b hb)
  blueXW := by
    intro x hx w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.blueXW a ha b hb)
  blueYZ := by
    intro y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    exact hmap _ _ _ (p.blueYZ a ha b hb)
  greenZW := by
    intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.greenZW a ha b hb)
  greenXY := by
    intro hZ x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hmap _ _ _ (p.greenXY (Finset.map_nonempty.mp hZ) a ha b hb)
  greenW := by
    intro hW x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hmap _ _ _ (p.greenW (by simpa using hW) ha hb (fun h => hxy (congrArg f h)))

def FourBlockCore.zero
    {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V) (v : V) : FourBlockCore c 0 where
  colors := Equiv.refl _
  X := ∅
  Y := ∅
  Z := ∅
  W := {v}
  disjointXY := by simp
  disjointZW := by simp
  disjointSides := by simp
  cardX := by simp
  cardY := by simp
  cardZ := by simp
  cardZW := by simp
  redXZ := by simp
  redYW := by simp
  blueXW := by simp
  blueYZ := by simp
  greenZW := by simp
  greenXY := by simp
  greenW := by simp

#print axioms FourBlockCore.map
#print axioms FourBlockCore.exists_outside

end MatchingStability
