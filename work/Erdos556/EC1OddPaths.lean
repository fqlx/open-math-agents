import EC1DensePaths

open Finset SimpleGraph

namespace EC1DensePaths

theorem odd_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {r d : ℕ}
    (hr : 1 ≤ r) (hX : r + 1 ≤ X.card) (hY : r + 2 * d + 1 ≤ Y.card)
    (hXY : Disjoint X Y)
    (hholes : ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    {a b : V} (ha : a ∈ X) (hb : b ∈ Y)
    (hbdeg : 2 ≤ (X.filter (G.Adj b)).card) :
    ∃ p : Fin (2 * r + 2) ↪ V,
      p 0 = a ∧ p (Fin.last (2 * r + 1)) = b ∧
      (∀ i : Fin (2 * r + 1), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨w, hw, hwa⟩ := Finset.exists_mem_ne (by omega : 1 < (X.filter (G.Adj b)).card) a
  have hwX : w ∈ X := (mem_filter.mp hw).1
  have hwb : G.Adj w b := (mem_filter.mp hw).2.symm
  have hY' : r + 2 * d ≤ (Y.erase b).card := by
    have hc := card_erase_add_one hb
    omega
  have hholes' : ∀ x ∈ X, ((Y.erase b).filter (fun y => ¬ G.Adj x y)).card ≤ d := by
    intro x hx
    exact (card_le_card (filter_subset_filter _ (erase_subset b Y))).trans (hholes x hx)
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ :=
    even_path G X (Y.erase b) hr hX hY' (hXY.mono_right (erase_subset b Y))
      hholes' ha hwX hwa.symm
  have hbnot : b ∉ Set.range p := by
    rintro ⟨i, hi⟩
    have h := hp_mem i
    rw [hi] at h
    rcases mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hXY h hb
    · exact (mem_erase.mp h).1 rfl
  let p' : Fin (2 * r + 2) ↪ V := Fin.Embedding.snoc p hbnot
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · change Fin.Embedding.snoc p hbnot (Fin.castSucc (0 : Fin (2 * r + 1))) = a
    rw [Fin.Embedding.snoc_castSucc]
    exact hp₀
  · exact Fin.Embedding.snoc_last
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change G.Adj (p' (Fin.last (2 * r)).castSucc) (p' (Fin.last (2 * r + 1)))
      rw [show p' = Fin.Embedding.snoc p hbnot from rfl,
        Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hp₁]
      exact hwb
    · change G.Adj (p' j.castSucc.castSucc) (p' j.succ.castSucc)
      simpa only [p', Fin.Embedding.snoc_castSucc] using hp j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show p' = Fin.Embedding.snoc p hbnot from rfl, Fin.Embedding.snoc_last]
      exact mem_union_right _ hb
    · rw [show p' = Fin.Embedding.snoc p hbnot from rfl, Fin.Embedding.snoc_castSucc]
      rcases mem_union.mp (hp_mem j) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_of_mem_erase h)

#print axioms odd_path

end EC1DensePaths
