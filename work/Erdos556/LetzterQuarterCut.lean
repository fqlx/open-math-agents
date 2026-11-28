import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
A finite quarter-cut lemma used in Letzter's completion argument for
monochromatic connected matchings. The averaging is proved by finite sums
and two Boolean-coordinate involutions; no probabilistic axiom is needed.
Credit: @fqlx; mathematical argument from Letzter, Claim 4.1.
-/

namespace LetzterCuts

open Finset
open scoped BigOperators

def flipAt {A : Type*} [DecidableEq A] (a : A) : Equiv.Perm (A → Bool) where
  toFun f x := if x=a then !(f x) else f x
  invFun f x := if x=a then !(f x) else f x
  left_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]
  right_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]

def hit {A : Type*} (a b : A) (f : A → Bool) : ℕ :=
  if f a = true ∧ f b = false then 1 else 0

theorem four_hits {A : Type*} [DecidableEq A]
    (a b : A) (hab : a ≠ b) (f : A → Bool) :
    hit a b f + hit a b (flipAt a f) + hit a b (flipAt b f) +
      hit a b (flipAt a (flipAt b f)) = 1 := by
  cases hfa : f a <;> cases hfb : f b <;>
    simp [hit,flipAt,hab,Ne.symm hab,hfa,hfb]

theorem four_mul_sum_hit {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) (hab : a ≠ b) :
    4 * (∑ f : A → Bool, hit a b f) = Fintype.card (A → Bool) := by
  have ha := Equiv.sum_comp (flipAt a) (hit a b)
  have hb := Equiv.sum_comp (flipAt b) (hit a b)
  have hab' := Equiv.sum_comp ((flipAt b).trans (flipAt a)) (hit a b)
  change (∑ f : A → Bool, hit a b (flipAt a (flipAt b f))) = _ at hab'
  calc
    4 * (∑ f : A → Bool, hit a b f) =
        ∑ f : A → Bool, (hit a b f + hit a b (flipAt a f) +
          hit a b (flipAt b f) + hit a b (flipAt a (flipAt b f))) := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,ha,hb,hab']
      omega
    _ = ∑ _f : A → Bool, 1 := by
      apply sum_congr rfl
      intro f _
      exact four_hits a b hab f
    _ = Fintype.card (A → Bool) := by simp

/-- From any indexed collection of unequal ordered pairs, retain at least a
quarter so that no left label equals any right label in the retained family. -/
theorem exists_quarter_cut
    {I A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (a b : I → A) (hne : ∀ i ∈ S, a i ≠ b i) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, a i ≠ b j := by
  classical
  let cut (f : A → Bool) := S.filter (fun i => f (a i)=true ∧ f (b i)=false)
  have hcut (f : A → Bool) : (cut f).card = ∑ i ∈ S, hit (a i) (b i) f := by
    simp only [cut,card_eq_sum_ones,sum_filter,hit]
  have total : 4 * (∑ f : A → Bool, (cut f).card) =
      S.card * Fintype.card (A → Bool) := by
    calc
      4 * (∑ f : A → Bool, (cut f).card) =
          ∑ i ∈ S, 4 * (∑ f : A → Bool, hit (a i) (b i) f) := by
        simp_rw [hcut]
        rw [sum_comm,mul_sum]
      _ = ∑ _i ∈ S, Fintype.card (A → Bool) := by
        apply sum_congr rfl
        intro i hi
        exact four_mul_sum_hit (a i) (b i) (hne i hi)
      _ = S.card * Fintype.card (A → Bool) := by simp
  obtain ⟨f,_,hmax⟩ := exists_max_image (univ : Finset (A → Bool))
    (fun f => (cut f).card) univ_nonempty
  have hsum : (∑ g : A → Bool, (cut g).card) ≤
      Fintype.card (A → Bool) * (cut f).card := by
    calc
      _ ≤ ∑ _g : A → Bool, (cut f).card := sum_le_sum (fun g hg => hmax g hg)
      _ = _ := by simp
  have hpos : 0 < Fintype.card (A → Bool) := Fintype.card_pos
  have hlarge : S.card ≤ 4*(cut f).card := by nlinarith
  refine ⟨cut f,filter_subset ..,hlarge,?_⟩
  intro i hi j hj heq
  have hi' := (mem_filter.mp hi).2.1
  have hj' := (mem_filter.mp hj).2.2
  rw [heq] at hi'
  simp_all

end LetzterCuts

#print axioms LetzterCuts.exists_quarter_cut
