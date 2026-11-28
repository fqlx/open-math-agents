import LetzterStarCuts
import Mathlib.Order.Preorder.Finite

open Finset SimpleGraph
open scoped BigOperators

namespace LetzterCuts

/-- The star representation and bounded missing degree allow completion by
deleting only a bounded number of vertices. The remaining graph is genuinely
complete; no missing edge is assigned an arbitrary colour. -/
theorem delete_vertices_to_complete
    {V B A : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (leaf : Fin 3 → V → A)
    (form : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u=comp k v ∧
      (head k u ∨ head k v ∨ leaf k u=leaf k v))
    (d : ℕ) (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d) :
    ∃ Z : Finset V, Z.card ≤ 128*(Fintype.card B)^6*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (c k).Adj u v := by
  classical
  let ends : V×V → Finset V := fun e => {e.1,e.2}
  let good : Finset (V×V) → Prop := fun E =>
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2) ∧
    (E : Set (V×V)).PairwiseDisjoint ends
  have hempty : good ∅ := by simp [good]
  obtain ⟨E,_,hmax⟩ := Finite.exists_le_maximal (p:=good) hempty
  have hgood : good E := hmax.1
  let Z := E.biUnion ends
  have hends {e : V×V} (he : e∈E) : ends e ⊆ Z :=
    fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
  have hright : Set.InjOn Prod.snd (E : Set (V×V)) := by
    intro e he f hf hef
    by_contra hne
    have hd := hgood.2 he hf hne
    have he2 : e.2 ∈ ends e := by simp [ends]
    have hf2 : e.2 ∈ ends f := by simp [ends,hef]
    exact Finset.disjoint_left.mp hd he2 hf2
  have hcross : ∀ e∈E, ∀ f∈E, e.1 ≠ f.2 := by
    intro e he f hf hef
    by_cases heq : e=f
    · subst f
      exact (hgood.1 e he).1 hef
    · have he1 : e.1 ∈ ends e := by simp [ends]
      have hf2 : e.1 ∈ ends f := by simp [ends,hef]
      exact Finset.disjoint_left.mp (hgood.2 he hf heq) he1 hf2
  have hbound : E.card ≤ 64*(Fintype.card B)^6*d :=
    nonedge_family_bound c comp head leaf form d hdegree E Prod.fst Prod.snd
      hright hcross (fun k e he => (hgood.1 e he).2 k)
  have hZ : Z.card ≤ 2*E.card := by
    calc
      Z.card ≤ ∑ e∈E, (ends e).card := card_biUnion_le
      _ ≤ ∑ _e∈E, 2 := sum_le_sum (fun e _ => by
        have h := card_insert_le e.1 ({e.2} : Finset V)
        simpa [ends] using h)
      _ = 2*E.card := by simp [Nat.mul_comm]
  refine ⟨Z,?_,?_⟩
  · calc
      Z.card ≤ 2*E.card := hZ
      _ ≤ 2*(64*(Fintype.card B)^6*d) := Nat.mul_le_mul_left 2 hbound
      _ = 128*(Fintype.card B)^6*d := by ring
  intro u v hu hv huv
  by_contra hnon
  push_neg at hnon
  have hnew : (u,v) ∉ E := by
    intro he
    exact hu (hends he (by simp [ends]))
  have hnewdis (e : V×V) (he : e∈E) : Disjoint (ends (u,v)) (ends e) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwE
    have hwZ := hends he hwE
    have hw' : w=u ∨ w=v := by simpa [ends] using hw
    rcases hw' with rfl | rfl
    · exact hu hwZ
    · exact hv hwZ
  have hgood' : good (insert (u,v) E) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨huv,hnon⟩
      · exact hgood.1 e he
    · intro e he f hf hef
      rcases mem_insert.mp he with rfl | he
      · rcases mem_insert.mp hf with rfl | hf
        · exact (hef rfl).elim
        · exact hnewdis f hf
      · rcases mem_insert.mp hf with rfl | hf
        · exact (hnewdis e he).symm
        · exact hgood.2 he hf hef
  have hle : insert (u,v) E ⊆ E := hmax.2 hgood' (subset_insert ..)
  exact hnew (hle (mem_insert_self ..))

end LetzterCuts

#print axioms LetzterCuts.delete_vertices_to_complete
