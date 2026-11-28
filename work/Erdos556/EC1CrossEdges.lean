import EC1DensePaths
import EC1PathUnits

/-!
# Wrong-color cross edges force a cycle in balanced EC1 cores

Two disjoint cross edges connect two prescribed-endpoint paths in disjoint
dense pairs. The generic path-unit theorem supplies the exact cycle embedding.
-/

open Finset SimpleGraph

namespace EC1CrossEdges

theorem cycle_of_two_paths {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k l : ℕ}
    (p : Fin (k + 1) ↪ V) (q : Fin (l + 1) ↪ V)
    (hsize : 3 ≤ k + l + 2)
    (hdisj : ∀ i j, p i ≠ q j)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hjoin₀ : G.Adj (p (Fin.last k)) (q 0))
    (hjoin₁ : G.Adj (q (Fin.last l)) (p 0)) :
    cycleGraph (k + l + 2) ⊑ G := by
  let L : Fin 2 → ℕ := ![k, l]
  let v : (i : Fin 2) → Fin (L i + 1) → V :=
    Fin.cases (fun j => p j)
      (fun i => Fin.cases (fun j => q j) (fun j => Fin.elim0 j) i)
  have hcount : (∑ i : Fin 2, (L i + 1)) = k + l + 2 := by
    simp only [Fin.sum_univ_two, L, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hinj : Function.Injective (fun a : (i : Fin 2) × Fin (L i + 1) => v a.1 a.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    fin_cases i <;> fin_cases j
    · change p a = p b at h
      have hab := p.injective h
      subst b
      rfl
    · change p a = q b at h
      exact (hdisj a b h).elim
    · change q a = p b at h
      exact (hdisj b a h.symm).elim
    · change q a = q b at h
      have hab := q.injective h
      subst b
      rfl
  have hpath : ∀ i (j : Fin (L i)), G.Adj (v i j.castSucc) (v i j.succ) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  have hjoin : ∀ i, G.Adj (v i (Fin.last (L i))) (v (finRotate 2 i) 0) := by
    intro i
    fin_cases i
    · exact hjoin₀
    · exact hjoin₁
  have hc := EC1PathUnits.cycle_of_path_units G L v (by omega) hinj hpath hjoin
  rw [hcount] at hc
  exact hc

theorem cycle_of_two_cross_edges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) {r s d : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hA : r + 1 ≤ A.card) (hB : r + 2 * d ≤ B.card)
    (hC : s + 1 ≤ C.card) (hD : s + 2 * d ≤ D.card)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hcomponents : Disjoint (A ∪ B) (C ∪ D))
    (hABholes : ∀ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ d)
    (hCDholes : ∀ c ∈ C, (D.filter (fun z => ¬ G.Adj c z)).card ≤ d)
    {a₁ a₂ c₁ c₂ : V}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hneA : a₁ ≠ a₂) (hneC : c₁ ≠ c₂)
    (he₁ : G.Adj a₁ c₁) (he₂ : G.Adj a₂ c₂) :
    cycleGraph (2 * (r + s + 1)) ⊑ G := by
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ :=
    EC1DensePaths.even_path G A B hr hA hB hAB hABholes ha₁ ha₂ hneA
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ :=
    EC1DensePaths.even_path G C D hs hC hD hCD hCDholes hc₂ hc₁ hneC.symm
  have hdisj : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hcomponents (hp_mem i) (h.symm ▸ hq_mem j)
  have hj₀ : G.Adj (p (Fin.last (2*r))) (q 0) := by
    rw [hp₁, hq₀]
    exact he₂
  have hj₁ : G.Adj (q (Fin.last (2*s))) (p 0) := by
    rw [hq₁, hp₀]
    exact he₁.symm
  convert cycle_of_two_paths G p q (by omega) hdisj hp hq hj₀ hj₁ using 1 <;> congr 1 <;> omega

theorem no_disjoint_cross_edges_of_no_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) {r s d : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hA : r + 1 ≤ A.card) (hB : r + 2 * d ≤ B.card)
    (hC : s + 1 ≤ C.card) (hD : s + 2 * d ≤ D.card)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hcomponents : Disjoint (A ∪ B) (C ∪ D))
    (hABholes : ∀ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ d)
    (hCDholes : ∀ c ∈ C, (D.filter (fun z => ¬ G.Adj c z)).card ≤ d)
    (hno : ¬ cycleGraph (2 * (r + s + 1)) ⊑ G) :
    ∀ a₁ ∈ A, ∀ c₁ ∈ C, ∀ a₂ ∈ A, ∀ c₂ ∈ C,
      G.Adj a₁ c₁ → G.Adj a₂ c₂ → a₁ = a₂ ∨ c₁ = c₂ := by
  intro a₁ ha₁ c₁ hc₁ a₂ ha₂ c₂ hc₂ he₁ he₂
  by_contra! h
  exact hno (cycle_of_two_cross_edges G A B C D hr hs hA hB hC hD hAB hCD
    hcomponents hABholes hCDholes ha₁ ha₂ hc₁ hc₂ h.1 h.2 he₁ he₂)

#print axioms cycle_of_two_cross_edges
#print axioms no_disjoint_cross_edges_of_no_cycle

end EC1CrossEdges
