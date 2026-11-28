import EC1SpecialVertices

open Finset SimpleGraph

namespace EC1InternalPaths

theorem prepend_path {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k+1) ↪ V) (a : V) (ha : a ∉ Set.range p)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hstart : G.Adj a (p 0)) :
    ∃ q : Fin (k+2) ↪ V,
      q 0 = a ∧ q (Fin.last (k+1)) = p (Fin.last k) ∧
      (∀ i : Fin (k+1), G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, q i = a ∨ ∃ j, q i = p j) := by
  let q : Fin (k+2) ↪ V := Fin.Embedding.cons p ha
  refine ⟨q,rfl,rfl,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hstart
    · exact hp j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨j,rfl⟩

theorem reverse_path {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k+1) ↪ V)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ q : Fin (k+1) ↪ V,
      q 0 = p (Fin.last k) ∧ q (Fin.last k) = p 0 ∧
      (∀ i : Fin k, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, ∃ j, q i = p j) := by
  let q : Fin (k+1) ↪ V := ⟨fun i => p i.rev, fun _ _ h => Fin.rev_injective (p.injective h)⟩
  refine ⟨q,?_,?_,?_,fun i => ⟨i.rev,rfl⟩⟩
  · change p (0 : Fin (k+1)).rev = p (Fin.last k)
    rw [Fin.rev_zero]
  · change p (Fin.last k).rev = p 0
    rw [Fin.rev_last]
  · intro i
    change G.Adj (p i.castSucc.rev) (p i.succ.rev)
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp i.rev).symm

/-- An internal edge in A changes the parity of an A-to-A path. -/
theorem same_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+2 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (huv : G.Adj u v) (hau : a ≠ u) (hav : a ≠ v)
    (hbu : b ≠ u) (hbv : b ≠ v) (hab : a ≠ b) :
    ∃ p : Fin (2*r+4) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+3)) = b ∧
      (∀ i : Fin (2*r+3), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < B.card)
  let A' := A \ {a,u}
  let B' := B.erase z
  have hA' : r+1 ≤ A'.card := by
    have hc := card_le_card_sdiff_add_card (s:=A) (t:={a,u})
    have ht : ({a,u} : Finset V).card ≤ 2 := by exact (card_pair hau).le
    dsimp only [A']; omega
  have hB' : r ≤ B'.card := by
    have hc := card_erase_add_one hz
    dsimp only [B']; omega
  have hsubA : A' ⊆ A := sdiff_subset
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := by simp [A',hv,hav.symm,huv.ne.symm]
  have hb' : b ∈ A' := by simp [A',hb,hab.symm,hbu]
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.even_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbv.symm
  have hout (w : V) (hwA : w ∉ A') (hwB : w ∉ B') : w ∉ Set.range p := by
    rintro ⟨i,hi⟩
    have hm := hi ▸ hpmem i
    exact (mem_union.mp hm).elim hwA hwB
  have huP : u ∉ Set.range p := hout u (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis hu (hsubB h))
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have hzP : z ∉ Set.range p := hout z
    (fun h => Finset.disjoint_left.mp hdis (hsubA h) hz) (by simp [B'])
  have hzP₁ : z ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ hz)
    · exact hzP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ z hzP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu z hz).symm)
  have haP : a ∉ Set.range p := hout a (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis ha (hsubB h))
  have haP₂ : a ∉ Set.range p₂ := by
    rintro ⟨i,hi⟩
    rcases hp₂mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis ha ((hi.symm.trans h).symm ▸ hz)
    · rcases hp₁mem j with h' | ⟨k,h'⟩
      · exact hau (hi.symm.trans (h.trans h'))
      · exact haP ⟨k,h'.symm.trans (h.symm.trans hi)⟩
  obtain ⟨p₃,hp₃0,hp₃1,hp₃,hp₃mem⟩ := prepend_path G p₂ a haP₂ hp₂
    (by rw [hp₂0]; exact hjoin a ha z hz)
  refine ⟨p₃,hp₃0,?_,hp₃,?_⟩
  · exact hp₃1.trans (hp₂1.trans (hp₁1.trans hp1))
  · intro i
    rcases hp₃mem i with h | ⟨j,h⟩
    · rw [h]; exact mem_union_left _ ha
    · rcases hp₂mem j with h' | ⟨k,h'⟩
      · rw [h,h']; exact mem_union_right _ hz
      · rcases hp₁mem k with h'' | ⟨l,h''⟩
        · rw [h,h',h'']; exact mem_union_left _ hu
        · rw [h,h',h'']; exact mem_union.mpr ((mem_union.mp (hpmem l)).imp (fun h => hsubA h) (fun h => hsubB h))

/-- An internal edge in A changes the parity of a B-to-B path. -/
theorem same_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+5 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ B) (hb : b ∈ B)
    (huv : G.Adj u v) (hab : a ≠ b) :
    ∃ p : Fin (2*r+4) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+3)) = b ∧
      (∀ i : Fin (2*r+3), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  let A' := A.erase u
  let B' := B.erase a
  have hA' : r+1 ≤ A'.card := by have hc := card_erase_add_one hu; dsimp [A']; omega
  have hB' : r+1 ≤ B'.card := by have hc := card_erase_add_one ha; dsimp [B']; omega
  have hsubA : A' ⊆ A := erase_subset _ _
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := mem_erase.mpr ⟨huv.ne.symm,hv⟩
  have hb' : b ∈ B' := mem_erase.mpr ⟨hab.symm,hb⟩
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  have hbdeg : 2 ≤ (A'.filter (G.Adj b)).card := by
    rw [filter_eq_self.mpr (fun x hx => (hjoin x (hsubA hx) b hb).symm)]
    omega
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.odd_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbdeg
  have huP : u ∉ Set.range p := by
    rintro ⟨i,hi⟩
    rcases mem_union.mp (hi ▸ hpmem i) with h | h
    · exact (notMem_erase _ _) h
    · exact Finset.disjoint_left.mp hdis hu (hsubB h)
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have haP : a ∉ Set.range p := by
    rintro ⟨i,hi⟩
    rcases mem_union.mp (hi ▸ hpmem i) with h | h
    · exact Finset.disjoint_left.mp hdis (hsubA h) ha
    · exact (notMem_erase _ _) h
  have haP₁ : a ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ ha)
    · exact haP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ a haP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu a ha).symm)
  refine ⟨p₂,hp₂0,hp₂1.trans (hp₁1.trans hp1),hp₂,?_⟩
  intro i
  rcases hp₂mem i with h | ⟨j,h⟩
  · rw [h]; exact mem_union_right _ ha
  · rcases hp₁mem j with h' | ⟨k,h'⟩
    · rw [h,h']; exact mem_union_left _ hu
    · rw [h,h']; exact mem_union.mpr ((mem_union.mp (hpmem k)).imp (fun h => hsubA h) (fun h => hsubB h))

/-- An internal edge in A changes the parity of an A-to-B path. -/
theorem opposite {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+5 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) (hb : b ∈ B)
    (huv : G.Adj u v) (hau : a ≠ u) (hav : a ≠ v) :
    ∃ p : Fin (2*r+5) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+4)) = b ∧
      (∀ i : Fin (2*r+4), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z,hz,hzb⟩ := exists_mem_ne (by omega : 1 < B.card) b
  let A' := A \ {a,u}
  let B' := B.erase z
  have hA' : r+1 ≤ A'.card := by
    have hc := card_le_card_sdiff_add_card (s:=A) (t:={a,u})
    have ht : ({a,u} : Finset V).card ≤ 2 := by exact (card_pair hau).le
    dsimp only [A']; omega
  have hB' : r+1 ≤ B'.card := by have hc := card_erase_add_one hz; dsimp [B']; omega
  have hsubA : A' ⊆ A := sdiff_subset
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := by simp [A',hv,hav.symm,huv.ne.symm]
  have hb' : b ∈ B' := mem_erase.mpr ⟨hzb.symm,hb⟩
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  have hbdeg : 2 ≤ (A'.filter (G.Adj b)).card := by
    rw [filter_eq_self.mpr (fun x hx => (hjoin x (hsubA hx) b hb).symm)]
    omega
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.odd_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbdeg
  have hout (w : V) (hwA : w ∉ A') (hwB : w ∉ B') : w ∉ Set.range p := by
    rintro ⟨i,hi⟩
    exact (mem_union.mp (hi ▸ hpmem i)).elim hwA hwB
  have huP : u ∉ Set.range p := hout u (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis hu (hsubB h))
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have hzP : z ∉ Set.range p := hout z
    (fun h => Finset.disjoint_left.mp hdis (hsubA h) hz) (by simp [B'])
  have hzP₁ : z ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ hz)
    · exact hzP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ z hzP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu z hz).symm)
  have haP : a ∉ Set.range p := hout a (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis ha (hsubB h))
  have haP₂ : a ∉ Set.range p₂ := by
    rintro ⟨i,hi⟩
    rcases hp₂mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis ha ((hi.symm.trans h).symm ▸ hz)
    · rcases hp₁mem j with h' | ⟨k,h'⟩
      · exact hau (hi.symm.trans (h.trans h'))
      · exact haP ⟨k,h'.symm.trans (h.symm.trans hi)⟩
  obtain ⟨p₃,hp₃0,hp₃1,hp₃,hp₃mem⟩ := prepend_path G p₂ a haP₂ hp₂
    (by rw [hp₂0]; exact hjoin a ha z hz)
  refine ⟨p₃,hp₃0,hp₃1.trans (hp₂1.trans (hp₁1.trans hp1)),hp₃,?_⟩
  intro i
  rcases hp₃mem i with h | ⟨j,h⟩
  · rw [h]; exact mem_union_left _ ha
  · rcases hp₂mem j with h' | ⟨k,h'⟩
    · rw [h,h']; exact mem_union_right _ hz
    · rcases hp₁mem k with h'' | ⟨l,h''⟩
      · rw [h,h',h'']; exact mem_union_left _ hu
      · rw [h,h',h'']; exact mem_union.mpr ((mem_union.mp (hpmem l)).imp (fun h => hsubA h) (fun h => hsubB h))

#print axioms same_left
#print axioms same_right
#print axioms opposite

end EC1InternalPaths
