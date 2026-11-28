import EC1OddPaths
import EC1PathHubs

open Finset SimpleGraph

namespace EC1SpecialVertices

theorem holes_zero_of_complete {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ 0 := by
  intro x hx
  have h : Y.filter (fun y => ¬ G.Adj x y) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy hn
    exact hn (hXY x hx y hy)
  simp only [h, card_empty, le_refl]

theorem cycle_of_same_orientation_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huA : 2 ≤ (A.filter (G.Adj u)).card) (huC : 2 ≤ (C.filter (G.Adj u)).card)
    (hvA : 2 ≤ (A.filter (G.Adj v)).card) (hvC : 2 ≤ (C.filter (G.Adj v)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj u)).card)
  obtain ⟨a₂, ha₂, hneA⟩ := Finset.exists_mem_ne (by omega : 1 < (A.filter (G.Adj v)).card) a₁
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter (G.Adj u)).card)
  obtain ⟨c₂, hc₂, hneC⟩ := Finset.exists_mem_ne (by omega : 1 < (C.filter (G.Adj v)).card) c₁
  let r := (m - 2) / 2
  let s := m - 2 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hrle : r ≤ m / 2 := by dsimp [r]; omega
  have hsle : s ≤ m / 2 := by dsimp [s, r]; omega
  have hrs : r + s + 2 = m := by dsimp [s, r]; omega
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ := EC1DensePaths.even_path G A B (d:=0)
    hr (by omega) (by omega) hABdis (holes_zero_of_complete G A B hAB)
    (mem_filter.mp ha₁).1 (mem_filter.mp ha₂).1 hneA.symm
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ := EC1DensePaths.even_path G C D (d:=0)
    hs (by omega) (by omega) hCDdis (holes_zero_of_complete G C D hCD)
    (mem_filter.mp hc₂).1 (mem_filter.mp hc₁).1 hneC
  have hpq : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hdis (hp_mem i) (h.symm ▸ hq_mem j)
  have huP : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_left _ (hi ▸ hp_mem i))
  have hvP : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_left _ (hi ▸ hp_mem i))
  have huQ : u ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_right _ (hi ▸ hq_mem i))
  have hvQ : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_right _ (hi ▸ hq_mem i))
  have hup : G.Adj u (p 0) := by rw [hp₀]; exact (mem_filter.mp ha₁).2
  have hpv : G.Adj (p (Fin.last (2*r))) v := by rw [hp₁]; exact (mem_filter.mp ha₂).2.symm
  have hvq : G.Adj v (q 0) := by rw [hq₀]; exact (mem_filter.mp hc₂).2
  have hqu : G.Adj (q (Fin.last (2*s))) u := by rw [hq₁]; exact (mem_filter.mp hc₁).2.symm
  convert EC1PathHubs.cycle_of_two_paths_and_hubs G p q u v hpq huP hvP huQ hvQ
    huv hp hq hup hpv hvq hqu using 1 <;> congr 1 <;> omega

theorem cycle_of_opposite_orientation_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huA : 1 ≤ (A.filter (G.Adj u)).card) (huC : 1 ≤ (C.filter (G.Adj u)).card)
    (hvB : 1 ≤ (B.filter (G.Adj v)).card) (hvD : 1 ≤ (D.filter (G.Adj v)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp huA
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hvB
  obtain ⟨c, hc⟩ := Finset.card_pos.mp huC
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hvD
  let r := (m - 3) / 2
  let s := m - 3 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hrle : r ≤ m / 2 := by dsimp [r]; omega
  have hsle : s ≤ m / 2 := by dsimp [s, r]; omega
  have hrs : r + s + 3 = m := by dsimp [s, r]; omega
  have hbdeg : 2 ≤ (A.filter (G.Adj b)).card := by
    have hfilter : A.filter (G.Adj b) = A := filter_eq_self.mpr
      (fun a haA => (hAB a haA b (mem_filter.mp hb).1).symm)
    rw [hfilter]
    omega
  have hcdeg : 2 ≤ (D.filter (G.Adj c)).card := by
    have hfilter : D.filter (G.Adj c) = D := filter_eq_self.mpr
      (fun d hdD => hCD c (mem_filter.mp hc).1 d hdD)
    rw [hfilter]
    omega
  have hDC : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c := fun d hd c hc => (hCD c hc d hd).symm
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ := EC1DensePaths.odd_path G A B (d:=0)
    hr (by omega) (by omega) hABdis (holes_zero_of_complete G A B hAB)
    (mem_filter.mp ha).1 (mem_filter.mp hb).1 hbdeg
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ := EC1DensePaths.odd_path G D C (d:=0)
    hs (by omega) (by omega) hCDdis.symm (holes_zero_of_complete G D C hDC)
    (mem_filter.mp hd).1 (mem_filter.mp hc).1 hcdeg
  have hq_mem' (i) : q i ∈ C ∪ D := by simpa only [union_comm D C] using hq_mem i
  have hpq : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hdis (hp_mem i) (h.symm ▸ hq_mem' j)
  have huP : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_left _ (hi ▸ hp_mem i))
  have hvP : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_left _ (hi ▸ hp_mem i))
  have huQ : u ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_right _ (hi ▸ hq_mem' i))
  have hvQ : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_right _ (hi ▸ hq_mem' i))
  have hup : G.Adj u (p 0) := by rw [hp₀]; exact (mem_filter.mp ha).2
  have hpv : G.Adj (p (Fin.last (2*r+1))) v := by rw [hp₁]; exact (mem_filter.mp hb).2.symm
  have hvq : G.Adj v (q 0) := by rw [hq₀]; exact (mem_filter.mp hd).2
  have hqu : G.Adj (q (Fin.last (2*s+1))) u := by rw [hq₁]; exact (mem_filter.mp hc).2.symm
  convert EC1PathHubs.cycle_of_two_paths_and_hubs G p q u v hpq huP hvP huQ hvQ
    huv hp hq hup hpv hvq hqu using 1 <;> congr 1 <;> omega

#print axioms cycle_of_same_orientation_hubs
#print axioms cycle_of_opposite_orientation_hubs

end EC1SpecialVertices
