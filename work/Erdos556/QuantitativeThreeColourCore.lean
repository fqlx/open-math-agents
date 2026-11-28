import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
Exclusive multicolour cores for quantitative connected-matching stability.
The labels 0, 1, 2 mean red, blue, green in the core geometry. Output extremal
partitions may use another permutation to match the absorption conventions.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

def Exclusive {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3) (u v : V) : Prop :=
  (c k).Adj u v ∧ ∀ j, j ≠ k → ¬ (c j).Adj u v

def ExclusiveBetween {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3)
    (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, Exclusive c k u v

theorem Exclusive.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3} {u v : V}
    (h : Exclusive c k u v) : Exclusive c k v u :=
  ⟨h.1.symm,fun j hj h' => h.2 j hj h'.symm⟩

theorem ExclusiveBetween.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3}
    {A B : Finset V} (h : ExclusiveBetween c k A B) : ExclusiveBetween c k B A :=
  fun v hv u hu => (h u hu v hv).symm

theorem exclusive_permuted_iff {V : Type*} (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (u v : V) :
    Exclusive (fun i => c (σ i)) k u v ↔ Exclusive c (σ k) u v := by
  constructor
  · rintro ⟨h,hnot⟩
    refine ⟨h,fun j hj => ?_⟩
    have hne : σ.symm j ≠ k := fun he => hj (by simpa [he] using (σ.apply_symm_apply j).symm)
    simpa using hnot (σ.symm j) hne
  · rintro ⟨h,hnot⟩
    exact ⟨h,fun j hj => hnot (σ j) (σ.injective.ne hj)⟩

theorem exclusive_zero_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 0 u v ↔ (c 0).Adj u v ∧ ¬ (c 1).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 1 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,h1,h2⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_one_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 1 u v ↔ (c 1).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,h0,h2⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_two_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 2 u v ↔ (c 2).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 1).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 1 (by decide)⟩
  · rintro ⟨h,h0,h1⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

structure QuantitativeFourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardXY : X.card + Y.card = 2 * (m - 4 * h)
  cardZW : Z.card + W.card = 2 * (m - 4 * h)
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerZ : 10 * h - 1 ≤ Z.card
  orderedZW : Z.card ≤ W.card
  redXZ : ExclusiveBetween c (colors 0) X Z
  redYW : ExclusiveBetween c (colors 0) Y W
  blueXW : ExclusiveBetween c (colors 1) X W
  blueYZ : ExclusiveBetween c (colors 1) Y Z
  greenXY : ExclusiveBetween c (colors 2) X Y
  greenZW : ExclusiveBetween c (colors 2) Z W

structure QuantitativeCliqueCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerW : 2 * m - 58 * h + 10 ≤ W.card
  redXW : ExclusiveBetween c (colors 0) X W
  blueYW : ExclusiveBetween c (colors 1) Y W
  greenW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (colors 2) u v

#print axioms exclusive_permuted_iff
#print axioms exclusive_zero_iff
#print axioms exclusive_one_iff
#print axioms exclusive_two_iff

end MatchingStability
