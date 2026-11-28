import EGMinimal
import EC1DensePaths

open Finset SimpleGraph

namespace EC1CorePaths

/-- A convenient unequal-path consequence of Erdős--Gallai.  The numerical
range here is deliberately small compared with the core size; no sharp
three-color path Ramsey theorem is assumed. -/
theorem prescribed_path {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (A : Finset V) (d : Fin 3 → ℕ)
    (hd : ∀ i, 1 ≤ d i)
    (hsize : 2*(d 0+d 1+d 2) ≤ A.card)
    (hcover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i, (c i).Adj x y) :
    ∃ i, ∃ p : Fin (2*d i+1) ↪ V,
      (∀ j, p j ∈ A) ∧
      (∀ j : Fin (2*d i), (c i).Adj (p j.castSucc) (p j.succ)) := by
  classical
  by_contra hbad
  let g : Fin 3 → SimpleGraph A := fun i => (c i).induce (A : Set V)
  have hbnd (i : Fin 3) : 2*(g i).edgeFinset.card ≤ (2*d i-1)*A.card := by
    apply (ErdosGallaiPath.edge_bound_of_path_length_le (g i) (2*d i-1) ?_).trans_eq (by simp)
    intro u v w hw
    by_contra hlong
    have hlen : 2*d i ≤ w.length := by omega
    let p : Fin (2*d i+1) ↪ V := ⟨fun j => (w.getVert j.val).val, by
      intro a b hab
      apply Fin.ext
      apply hw.getVert_injOn
      · change a.val ≤ w.length
        have := a.isLt
        omega
      · change b.val ≤ w.length
        have := b.isLt
        omega
      · exact Subtype.ext hab⟩
    apply hbad
    refine ⟨i,p,fun j => (w.getVert j.val).property,?_⟩
    intro j
    exact w.adj_getVert_succ (i := j.val) (by have := j.isLt; omega)
  have hcov : (⊤ : SimpleGraph A).edgeFinset ⊆
      univ.biUnion (fun i : Fin 3 => (g i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet,top_adj] at he
      obtain ⟨i,hi⟩ := hcover x.val x.property y.val y.property
        (fun h => he (Subtype.ext h))
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_edgeFinset.mpr hi⟩
  have hcard : (⊤ : SimpleGraph A).edgeFinset.card ≤ ∑ i : Fin 3, (g i).edgeFinset.card :=
    (card_le_card hcov).trans card_biUnion_le
  have htop : (⊤ : SimpleGraph A).edgeFinset.card = Nat.choose A.card 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V:=A)
  have hchoose : 2*Nat.choose A.card 2 = A.card*(A.card-1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  have hedges : A.card*(A.card-1) ≤
      2*((g 0).edgeFinset.card+(g 1).edgeFinset.card+(g 2).edgeFinset.card) := by
    rw [htop] at hcard
    rw [← hchoose]
    have h := Nat.mul_le_mul_left 2 hcard
    simpa only [Fin.sum_univ_three,add_assoc] using h
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hcoef : (2*d 0-1)+(2*d 1-1)+(2*d 2-1)+2 ≤ A.card := by omega
  have hmul := Nat.mul_le_mul_right A.card hcoef
  have hpred : A.card-1+1=A.card := by omega
  have h0 := hbnd 0
  have h1 := hbnd 1
  have h2 := hbnd 2
  nlinarith

/-- Keep a prescribed initial segment of an embedded path. -/
theorem initial_segment {V : Type*} (G : SimpleGraph V) {a b : ℕ}
    (hab : a ≤ b) (p : Fin (b+1) ↪ V)
    (hp : ∀ i : Fin b, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ q : Fin (a+1) ↪ V,
      (∀ i : Fin a, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, ∃ j, q i=p j) := by
  let q : Fin (a+1) ↪ V := (Fin.castLEEmb (Nat.add_le_add_right hab 1)).trans p
  refine ⟨q,?_,fun i => ⟨Fin.castLE (Nat.add_le_add_right hab 1) i,rfl⟩⟩
  intro i
  exact hp (Fin.castLE hab i)

#print axioms prescribed_path
#print axioms initial_segment

end EC1CorePaths
