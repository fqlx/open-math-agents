import FourBlockPathSupport
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Tactic

/-!
# Prescribed-endpoint paths in dense bipartite pairs

These finite path embeddings are intended for the EC1 cleaning argument.
Their vertices lie in the two specified sets, and their exact endpoints and
lengths allow them to be concatenated by the path-unit cycle constructor.
-/

open Finset SimpleGraph

namespace EC1DensePaths

theorem exists_embedding_first_last {V : Type*} [DecidableEq V]
    (X : Finset V) {r : ℕ} (hr : 1 ≤ r) (hX : r + 1 ≤ X.card)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ x : Fin (r + 1) ↪ V,
      (∀ i, x i ∈ X) ∧ x 0 = a ∧ x (Fin.last r) = b := by
  classical
  let e₂ : Fin 2 ↪ X :=
    ⟨fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨e, he⟩ := FourBlockPaths.extend_fin_embedding
    (show 2 ≤ r + 1 by omega) e₂ (by simpa using hX)
  have he0 : (e 0).val = a := by
    have h := congrArg (fun z : X => z.val) (he (0 : Fin 2))
    change (e ⟨0, by omega⟩).val = a at h
    exact h
  have he1 : (e 1).val = b := by
    have h := congrArg (fun z : X => z.val) (he (1 : Fin 2))
    change (e ⟨1, by omega⟩).val = b at h
    have hone : (1 : Fin (r + 1)) = ⟨1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hone]
    exact h
  let σ := Equiv.swap (1 : Fin (r + 1)) (Fin.last r)
  let x : Fin (r + 1) ↪ V :=
    ⟨fun i => (e (σ i)).val, Subtype.val_injective.comp (e.injective.comp σ.injective)⟩
  have h01 : (0 : Fin (r + 1)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h0last : (0 : Fin (r + 1)) ≠ Fin.last r := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  refine ⟨x, fun i => (e (σ i)).property, ?_, ?_⟩
  · change (e (Equiv.swap 1 (Fin.last r) 0)).val = a
    rw [Equiv.swap_apply_of_ne_of_ne h01 h0last]
    exact he0
  · change (e (Equiv.swap 1 (Fin.last r) (Fin.last r))).val = b
    rw [Equiv.swap_apply_right]
    exact he1

theorem even_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {r d : ℕ}
    (hr : 1 ≤ r) (hX : r + 1 ≤ X.card) (hY : r + 2 * d ≤ Y.card)
    (hXY : Disjoint X Y)
    (hholes : ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ p : Fin (2 * r + 1) ↪ V,
      p 0 = a ∧ p (Fin.last (2 * r)) = b ∧
      (∀ i : Fin (2 * r), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨x, hxX, hxa, hxb⟩ := exists_embedding_first_last X hr hX ha hb hab
  let t (i : Fin r) := Y.filter (fun y => G.Adj (x i.castSucc) y ∧ G.Adj (x i.succ) y)
  have hrow (i : Fin r) : r ≤ (t i).card := by
    let L := Y.filter (fun y => ¬ G.Adj (x i.castSucc) y)
    let R := Y.filter (fun y => ¬ G.Adj (x i.succ) y)
    have hL : L.card ≤ d := hholes _ (hxX _)
    have hR : R.card ≤ d := hholes _ (hxX _)
    have hsub : Y ⊆ t i ∪ (L ∪ R) := by
      intro y hy
      by_cases h1 : G.Adj (x i.castSucc) y
      · by_cases h2 : G.Adj (x i.succ) y
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, h1, h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hy, h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy, h1⟩))
    have hc := (card_le_card hsub).trans (card_union_le ..)
    have hc' := card_union_le L R
    omega
  have hall : ∀ s : Finset (Fin r), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have hs : s.card ≤ r := by simpa using card_le_univ s
    have ht : (t i).card ≤ (s.biUnion t).card :=
      card_le_card (fun y hy => mem_biUnion.mpr ⟨i, hi, hy⟩)
    exact hs.trans ((hrow i).trans ht)
  obtain ⟨y, hy, hyt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hyY (i) : y i ∈ Y := (mem_filter.mp (hyt i)).1
  have hxy (i : Fin (r + 1)) (j : Fin r) : x i ≠ y j := by
    intro h
    exact Finset.disjoint_left.mp hXY (hxX i) (h.symm ▸ hyY j)
  let f (i : Fin (2 * r + 1)) : V :=
    if h : i.val % 2 = 0 then
      x ⟨i.val / 2, by have := i.isLt; omega⟩
    else
      y ⟨i.val / 2, by have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split at hij <;> split at hij
    · have h := congrArg Fin.val (x.injective hij)
      change i.val / 2 = j.val / 2 at h
      exact Fin.ext (by omega)
    · exact (hxy _ _ hij).elim
    · exact (hxy _ _ hij.symm).elim
    · have h := congrArg Fin.val (hy hij)
      change i.val / 2 = j.val / 2 at h
      exact Fin.ext (by omega)
  refine ⟨⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · change f 0 = a
    simpa [f] using hxa
  · change f (Fin.last (2 * r)) = b
    simp only [f, Fin.val_last, Nat.mul_mod_right, dite_true]
    convert hxb using 1
    congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  · intro i
    change G.Adj (f i.castSucc) (f i.succ)
    by_cases h0 : i.val % 2 = 0
    · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp only [f, Fin.val_castSucc, Fin.val_succ, dif_pos h0, dif_neg h1]
      have hi : i.val / 2 < r := by have := i.isLt; omega
      have h := (mem_filter.mp (hyt ⟨i.val / 2, hi⟩)).2.1
      convert h using 1 <;> congr 1 <;> apply Fin.ext <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · have h1 : (i.val + 1) % 2 = 0 := by omega
      simp only [f, Fin.val_castSucc, Fin.val_succ, dif_neg h0, dif_pos h1]
      have hi : i.val / 2 < r := by have := i.isLt; omega
      have h := (mem_filter.mp (hyt ⟨i.val / 2, hi⟩)).2.2.symm
      convert h using 1 <;> congr 1 <;> apply Fin.ext <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · intro i
    change f i ∈ X ∪ Y
    dsimp only [f]
    split
    · exact mem_union_left _ (hxX _)
    · exact mem_union_right _ (hyY _)

#print axioms exists_embedding_first_last
#print axioms even_path

end EC1DensePaths
