import ErdosGallaiAudit
import FourBlockPathSupport

/-!
A finite hub subcase of the exact four-block large-even-cycle configuration.
The path edge bound is extracted with its original provenance in ErdosGallaiAudit.
The final cycle splice is @abduljaleel's LeftToSolve note55332.
-/

namespace FourBlockPaths

open SimpleGraph Finset

/-- In a three-coloured complete hub `A`, with three complete joins of different
colours to nonempty smaller blocks `B i`, the range `|A| ≤ 2*m+1` forces `C_(2*m)`.
The edges outside the hub play no role in this subcase. -/
theorem hub_cycle_of_card_le_two_mul_add_one {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (A : Finset V) (B : Fin 3 → Finset V)
    (m : ℕ) (hm : 2 ≤ m)
    (hsmall : ∀ i, 0 < (B i).card ∧ (B i).card < m)
    (hcount : A.card + (B 0).card + (B 1).card + (B 2).card = 4 * m)
    (hmax : A.card ≤ 2 * m + 1)
    (hdisj : ∀ i, Disjoint A (B i))
    (hcross : ∀ i, ∀ x ∈ A, ∀ y ∈ B i, (c i).Adj x y)
    (hcover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i, (c i).Adj x y) :
    ∃ i, cycleGraph (2 * m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2 * m) ⊑ c i := fun i hi => hbad ⟨i, hi⟩
  let d : Fin 3 → SimpleGraph A := fun i => (c i).induce (A : Set V)
  have hroom (i : Fin 3) : 2 * m ≤ A.card + (B i).card := by
    have hb0 := (hsmall 0).2
    have hb1 := (hsmall 1).2
    have hb2 := (hsmall 2).2
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl <;> omega
  have hbnd (i : Fin 3) :
      2 * (d i).edgeFinset.card ≤ (2 * (m - (B i).card) - 1) * A.card := by
    apply (ErdosGallaiPath.edge_bound_of_path_length_le (d i)
      (2 * (m - (B i).card) - 1) ?_).trans_eq (by simp)
    intro u v p hp
    by_contra hlong
    have hlen : 2 * (m - (B i).card) ≤ p.length := by omega
    have hbi := hsmall i
    have hr := hroom i
    exact hno i (cycle_of_path_and_complete_join (c i) A (B i) hm
      (by omega : m - (B i).card < m)
      (by omega) (by omega) (hdisj i) (hcross i) p hp hlen)
  have hcov : (⊤ : SimpleGraph A).edgeFinset ⊆
      univ.biUnion (fun i : Fin 3 => (d i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, top_adj] at he
      obtain ⟨i, hi⟩ := hcover x.val x.property y.val y.property
        (fun h => he (Subtype.ext h))
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_edgeFinset.mpr hi⟩
  have hcard : (⊤ : SimpleGraph A).edgeFinset.card ≤
      ∑ i : Fin 3, (d i).edgeFinset.card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have htop : (⊤ : SimpleGraph A).edgeFinset.card = Nat.choose A.card 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := A)
  have hchoose : 2 * Nat.choose A.card 2 = A.card * (A.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  rw [htop] at hcard
  have hedges : A.card * (A.card - 1) ≤
      2 * ((d 0).edgeFinset.card + (d 1).edgeFinset.card + (d 2).edgeFinset.card) := by
    rw [← hchoose]
    have h := Nat.mul_le_mul_left 2 hcard
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hb0 := hsmall 0
  have hb1 := hsmall 1
  have hb2 := hsmall 2
  have hcoef : (2 * (m - (B 0).card) - 1) +
      (2 * (m - (B 1).card) - 1) + (2 * (m - (B 2).card) - 1) + 2 ≤ A.card := by
    omega
  have hmul := Nat.mul_le_mul_right A.card hcoef
  have hpos : 0 < A.card := by omega
  have hpred : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (by omega)
  have h0 := hbnd 0
  have h1 := hbnd 1
  have h2 := hbnd 2
  nlinarith

end FourBlockPaths

#print axioms FourBlockPaths.hub_cycle_of_card_le_two_mul_add_one
