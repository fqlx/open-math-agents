import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx.
-/

open SimpleGraph Finset

namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (hy : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, i.val < k → y i ≠ z j)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hsingle : ∀ i, k ≤ i.val → G.Adj (x i) (z i))
    (hdouble : ∀ i, i.val < k → G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let ix (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let isX (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let isY (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if isX a then x (ix a) else if isY a then y (ix a) else z (ix a)
  have xrep (a) (ha : isX a) :
      (a.val = 3 * (ix a).val ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX] at *
    split <;> omega
  have yrep (a) (ha : isY a) :
      a.val = 3 * (ix a).val + 1 ∧ (ix a).val < k := by
    dsimp only [ix, isY] at *
    split <;> omega
  have zrep (a) (ha : ¬ isX a) (ha' : ¬ isY a) :
      (a.val = 3 * (ix a).val + 2 ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k + 1 ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX, isY] at *
    split <;> omega
  have hinj : Function.Injective f := by
    intro a c hac
    by_cases ha : isX a
    · by_cases hc : isX c
      · have he := congrArg Fin.val (x.injective (by simpa only [f, if_pos ha, if_pos hc] using hac))
        have ha' := xrep a ha
        have hc' := xrep c hc
        apply Fin.ext
        omega
      · by_cases hcy : isY c
        · exact (hxy _ _ (yrep c hcy).2 (by simpa only [f, if_pos ha, if_neg hc, if_pos hcy] using hac)).elim
        · exact (hxz _ _ (by simpa only [f, if_pos ha, if_neg hc, if_neg hcy] using hac)).elim
    · by_cases hay : isY a
      · by_cases hc : isX c
        · exact (hxy _ _ (yrep a hay).2 (by simpa only [f, if_neg ha, if_pos hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · have he := congrArg Fin.val (hy (ix a) (ix c) (yrep a hay).2 (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_pos hcy] using hac))
            have ha' := yrep a hay
            have hc' := yrep c hcy
            exact Fin.ext (by omega)
          · exact (hyz _ _ (yrep a hay).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy] using hac)).elim
      · by_cases hc : isX c
        · exact (hxz _ _ (by simpa only [f, if_neg ha, if_neg hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · exact (hyz _ _ (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_pos hcy] using hac.symm)).elim
          · have he := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_neg hcy] using hac))
            have ha' := zrep a ha hay
            have hc' := zrep c hc hcy
            apply Fin.ext
            omega
  have rotval (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (hstep : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have haLt := a.isLt
    have hcLt := c.isLt
    have hiaLt := (ix a).isLt
    have hicLt := (ix c).isLt
    rw [Fin.val_sub] at hstep
    have hac : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inr (by omega)
    by_cases ha : isX a
    · have har := xrep a ha
      have hc : ¬ isX c := by
        intro h
        have hcr := xrep c h
        omega
      by_cases hcy : isY c
      · have hcr := yrep c hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_pos ha, if_neg hc, if_pos hcy, he] using hmatch (ix c) hcr.2
      · have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        have hi : k ≤ (ix c).val := by omega
        simpa only [f, if_pos ha, if_neg hc, if_neg hcy, he] using hsingle (ix c) hi
    · by_cases hay : isY a
      · have har := yrep a hay
        have hc : ¬ isX c := by
          intro h
          have hcr := xrep c h
          omega
        have hcy : ¬ isY c := by
          intro h
          have hcr := yrep c h
          omega
        have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy, ← he] using hdouble (ix a) har.2
      · have har := zrep a ha hay
        have hc : isX c := by
          by_contra hn
          by_cases hyc : isY c
          · have hcr := yrep c hyc
            omega
          · have hcr := zrep c hn hyc
            omega
        have hcr := xrep c hc
        have he : finRotate b (ix a) = ix c := by
          apply Fin.ext
          rw [rotval]
          by_cases hlast : (ix a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg ha, if_neg hay, if_pos hc, he] using hnext (ix a)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a c hac
  rcases cycleGraph_adj'.mp hac with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice

#print axioms MatchingSplice.cycle_of_slots
