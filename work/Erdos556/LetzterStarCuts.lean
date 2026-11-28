import LetzterQuarterCut
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
The bounded-type part of Letzter's completion argument, separated from
the saturated-star structural theorem. Credit: @fqlx.
-/

namespace LetzterCuts

open Finset SimpleGraph

theorem one_colour_cut
    {I V B A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (left right : I → V) (G : SimpleGraph V)
    (comp : V → B) (head : V → Prop) (leaf : V → A)
    (form : ∀ u v, G.Adj u v ↔ u ≠ v ∧ comp u = comp v ∧
      (head u ∨ head v ∨ leaf u = leaf v))
    (lc rc : B) (hleft : ∀ i ∈ S, comp (left i) = lc)
    (hright : ∀ i ∈ S, comp (right i) = rc)
    (hne : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (hnon : ∀ i ∈ S, ¬ G.Adj (left i) (right i)) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (left i) (right j) := by
  classical
  by_cases hc : lc = rc
  · have comps (i) (hi : i∈S) (j) (hj : j∈S) : comp (left i)=comp (right j) :=
      (hleft i hi).trans (hc.trans (hright j hj).symm)
    have noleft (i) (hi : i∈S) : ¬ head (left i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inl h⟩)
    have noright (i) (hi : i∈S) : ¬ head (right i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inr (Or.inl h)⟩)
    have diff (i) (hi : i∈S) : leaf (left i) ≠ leaf (right i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inr (Or.inr h)⟩)
    obtain ⟨T,hT,hsize,hcut⟩ := exists_quarter_cut S (leaf ∘ left) (leaf ∘ right) diff
    refine ⟨T,hT,hsize,?_⟩
    intro i hi j hj hadj
    rcases ((form ..).mp hadj).2.2 with h | h | h
    · exact noleft i (hT hi) h
    · exact noright j (hT hj) h
    · exact hcut i hi j hj h
  · refine ⟨S,subset_rfl,by omega,?_⟩
    intro i hi j hj hadj
    exact hc ((hleft i hi).symm.trans (((form ..).mp hadj).2.1.trans (hright j hj)))

/-- If each colour component is a complete blow-up of a star, and there are
at most `card B` components of each colour, a bounded missing degree bounds
every disjoint family of nonedges. Component labels alone suffice for the
type count; a nonedge inside one component already forces both ends into tails. -/
theorem nonedge_family_bound
    {I V B A : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (leaf : Fin 3 → V → A)
    (form : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
      (head k u ∨ head k v ∨ leaf k u = leaf k v))
    (d : ℕ) (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d)
    (S : Finset I) (left right : I → V)
    (hrinj : Set.InjOn right S)
    (hne : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (hnon : ∀ k i, i∈S → ¬ (c k).Adj (left i) (right i)) :
    S.card ≤ 64 * (Fintype.card B)^6 * d := by
  classical
  by_contra hbad
  have hbig : 64 * (Fintype.card B)^6 * d < S.card := by omega
  let P := (Fin 3 → B) × (Fin 3 → B)
  let τ : I → P := fun i => (fun k => comp k (left i), fun k => comp k (right i))
  have hP : Fintype.card P = (Fintype.card B)^6 := by
    simp only [P,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    ring
  obtain ⟨p,_,hlarge⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=S) (t:=univ) (f:=τ) (n:=64*d) (fun _ _ => mem_univ _) (by
      calc
        (univ : Finset P).card * (64*d) = 64 * (Fintype.card B)^6 * d := by
          rw [card_univ,hP]
          ring
        _ < S.card := hbig)
  let S₀ := S.filter (fun i => τ i = p)
  change 64*d < S₀.card at hlarge
  have hS₀ : S₀ ⊆ S := filter_subset ..
  have cut (k : Fin 3) (T : Finset I) (hT : T⊆S₀) :
      ∃ U ⊆ T, T.card ≤ 4*U.card ∧
        ∀ i∈U, ∀ j∈U, ¬ (c k).Adj (left i) (right j) := by
    apply one_colour_cut T left right (c k) (comp k) (head k) (leaf k)
      (form k) (p.1 k) (p.2 k)
    · intro i hi
      exact congrArg (fun q : P => q.1 k) ((mem_filter.mp (hT hi)).2)
    · intro i hi
      exact congrArg (fun q : P => q.2 k) ((mem_filter.mp (hT hi)).2)
    · intro i hi j hj
      exact hne i (hS₀ (hT hi)) j (hS₀ (hT hj))
    · intro i hi
      exact hnon k i (hS₀ (hT hi))
  obtain ⟨S₁,hS₁,hsize₁,hn₀⟩ := cut 0 S₀ subset_rfl
  obtain ⟨S₂,hS₂,hsize₂,hn₁⟩ := cut 1 S₁ hS₁
  obtain ⟨S₃,hS₃,hsize₃,hn₂⟩ := cut 2 S₂ (hS₂.trans hS₁)
  have hS₃S : S₃ ⊆ S := hS₃.trans (hS₂.trans (hS₁.trans hS₀))
  have hdlt : d < S₃.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S₃.card by omega)
  have hcross : S₃.image right ⊆ univ.filter
      (fun v => left i ≠ v ∧ ∀ k, ¬ (c k).Adj (left i) v) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨mem_univ _,hne i (hS₃S hi) j (hS₃S hj),?_⟩
    intro k
    fin_cases k
    · exact hn₀ i (hS₂ (hS₃ hi)) j (hS₂ (hS₃ hj))
    · exact hn₁ i (hS₃ hi) j (hS₃ hj)
    · exact hn₂ i hi j hj
  have hcard : (S₃.image right).card = S₃.card :=
    card_image_of_injOn (hrinj.mono hS₃S)
  have hbound := (card_le_card hcross).trans (hdegree (left i))
  rw [hcard] at hbound
  omega

end LetzterCuts

#print axioms LetzterCuts.nonedge_family_bound
