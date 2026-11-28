import EC1CrossEdges

open SimpleGraph

namespace EC1PathHubs

theorem extend_path_ends {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k + 1) ↪ V) (u v : V)
    (hu : u ∉ Set.range p) (hv : v ∉ Set.range p) (huv : u ≠ v)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hstart : G.Adj u (p 0)) (hend : G.Adj (p (Fin.last k)) v) :
    ∃ p' : Fin (k + 3) ↪ V,
      p' 0 = u ∧ p' (Fin.last (k + 2)) = v ∧
      (∀ i : Fin (k + 2), G.Adj (p' i.castSucc) (p' i.succ)) ∧
      (∀ i, p' i = u ∨ p' i = v ∨ ∃ j, p' i = p j) := by
  let q : Fin (k + 2) ↪ V := Fin.Embedding.cons p hu
  have hvq : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      change u = v at h
      exact huv h
    · intro h
      change p j = v at h
      exact hv ⟨j, h⟩
  have hq : ∀ i : Fin (k + 1), G.Adj (q i.castSucc) (q i.succ) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change G.Adj u (p 0)
      exact hstart
    · change G.Adj (p j.castSucc) (p j.succ)
      exact hp j
  have hqlast : q (Fin.last (k + 1)) = p (Fin.last k) := rfl
  let p' : Fin (k + 3) ↪ V := Fin.Embedding.snoc q hvq
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · change Fin.Embedding.snoc q hvq (Fin.castSucc (0 : Fin (k + 2))) = u
    rw [Fin.Embedding.snoc_castSucc]
    rfl
  · exact Fin.Embedding.snoc_last
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change G.Adj (p' (Fin.last (k + 1)).castSucc) (p' (Fin.last (k + 2)))
      rw [show p' = Fin.Embedding.snoc q hvq from rfl,
        Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hqlast]
      exact hend
    · change G.Adj (p' j.castSucc.castSucc) (p' j.succ.castSucc)
      simpa only [p', Fin.Embedding.snoc_castSucc] using hq j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show p' = Fin.Embedding.snoc q hvq from rfl, Fin.Embedding.snoc_last]
      exact Or.inr (Or.inl rfl)
    · rw [show p' = Fin.Embedding.snoc q hvq from rfl, Fin.Embedding.snoc_castSucc]
      refine Fin.cases ?_ (fun z => ?_) j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨z, rfl⟩)

theorem cycle_of_two_paths_and_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k l : ℕ}
    (p : Fin (k + 1) ↪ V) (q : Fin (l + 1) ↪ V) (u v : V)
    (hdisj : ∀ i j, p i ≠ q j)
    (huP : u ∉ Set.range p) (hvP : v ∉ Set.range p)
    (huQ : u ∉ Set.range q) (hvQ : v ∉ Set.range q) (huv : u ≠ v)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hup : G.Adj u (p 0)) (hpv : G.Adj (p (Fin.last k)) v)
    (hvq : G.Adj v (q 0)) (hqu : G.Adj (q (Fin.last l)) u) :
    cycleGraph (k + l + 4) ⊑ G := by
  obtain ⟨p', hp'₀, hp'₁, hp', hp'mem⟩ :=
    extend_path_ends G p u v huP hvP huv hp hup hpv
  have hdisj' : ∀ i j, p' i ≠ q j := by
    intro i j h
    rcases hp'mem i with hi | hi | ⟨z, hi⟩
    · exact huQ ⟨j, h.symm.trans hi⟩
    · exact hvQ ⟨j, h.symm.trans hi⟩
    · exact hdisj z j (hi.symm.trans h)
  have hj₀ : G.Adj (p' (Fin.last (k + 2))) (q 0) := by
    rw [hp'₁]
    exact hvq
  have hj₁ : G.Adj (q (Fin.last l)) (p' 0) := by
    rw [hp'₀]
    exact hqu
  convert EC1CrossEdges.cycle_of_two_paths G p' q (by omega) hdisj' hp' hq hj₀ hj₁ using 1 <;>
    congr 1 <;> omega

#print axioms extend_path_ends
#print axioms cycle_of_two_paths_and_hubs

end EC1PathHubs
