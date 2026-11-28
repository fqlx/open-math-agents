import ConnectedMatchingBridges

/-!
Append an arbitrary bipartite matching to a complete join while preserving
connectedness. This supplies the second König-cover step in quantitative
two-colour bipartite stability. New proof: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_bipartite_family_and_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (P : Finset (V×V))
    (hXY : Disjoint X Y) (hXD : Disjoint X D) (hYD : Disjoint Y D)
    (hY : Y.Nonempty)
    (hP : ∀ e ∈ P, e.1 ∈ X ∧ e.2 ∈ D ∧ G.Adj e.1 e.2)
    (huniq : ∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q)
    (hjoin : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d)
    (hsize : Y.card+P.card ≤ D.card) :
    HasCM G (Y.card+P.card) := by
  classical
  let T := P.image Prod.snd
  have hTD : T ⊆ D := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (hP p hp).2.1
  have hTcard : T.card = P.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    exact huniq p hp q hq (Or.inr he)
  have hDminus : Y.card ≤ (D\T).card := by
    rw [card_sdiff_of_subset hTD,hTcard]
    omega
  obtain ⟨M,hM,hMsize,hMsub,hMr⟩ := matching_in_complete_join G Y (D\T) Y.card
    (hYD.mono_right sdiff_subset) le_rfl hDminus
    (fun y hy d hd => hjoin y hy d (mem_sdiff.mp hd).1)
  let left : P → V := fun p => p.val.1
  let right : P → V := fun p => p.val.2
  have hleft : Function.Injective left := by
    intro p q h
    exact Subtype.ext (huniq p p.property q q.property (Or.inl h))
  have hright : Function.Injective right := by
    intro p q h
    exact Subtype.ext (huniq p p.property q q.property (Or.inr h))
  have hends : ∀ p q, left p ≠ right q := by
    intro p q he
    apply Finset.disjoint_left.mp hXD (hP p p.property).1
    change left p ∈ D
    rw [he]
    exact (hP q q.property).2.1
  obtain ⟨N,hN,hNv,hNcard⟩ := matching_of_injective_endpoints G left right
    hleft hright hends (fun p => (hP p p.property).2.2)
  have hNsub : N.verts ⊆ (X : Set V) ∪ (T : Set V) := by
    intro v hv
    rw [hNv] at hv
    rcases hv with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl (hP p p.property).1
    · exact Or.inr (mem_image.mpr ⟨p,p.property,rfl⟩)
  have hregions : Disjoint ((Y : Set V) ∪ ((D\T : Finset V) : Set V))
      ((X : Set V) ∪ (T : Set V)) := by
    rw [Set.disjoint_left]
    intro v hv hw
    rcases hv with hy | hd
    · rcases hw with hx | ht
      · exact Finset.disjoint_left.mp hXY hx hy
      · exact Finset.disjoint_left.mp hYD hy (hTD ht)
    · have hd' := mem_sdiff.mp hd
      rcases hw with hx | ht
      · exact Finset.disjoint_left.mp hXD hx hd'.1
      · exact hd'.2 ht
  obtain ⟨y,hy⟩ := hY
  have hNr : ∀ v ∈ N.verts, G.Reachable v y := by
    intro v hv
    rw [hNv] at hv
    rcases hv with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact (hP p p.property).2.2.reachable.trans
        (hjoin y hy (right p) (hP p p.property).2.1).symm.reachable
    · exact (hjoin y hy (right p) (hP p p.property).2.1).symm.reachable
  exact HasCM.of_two_matchings G M N hM hN (hregions.mono hMsub hNsub)
    Y.card P.card hMsize (by simpa only [Fintype.card_coe] using hNcard.ge)
    y y (fun v hv => hMr v hv y (Or.inl hy)) hNr Reachable.rfl

/-- A large complete join forces a small vertex cover for all extra blue
edges from a disjoint left class. The threshold is exactly `s-|Y|`. -/
theorem cover_extra_edges_beside_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (s : ℕ)
    (hXY : Disjoint X Y) (hXD : Disjoint X D) (hYD : Disjoint Y D)
    (hY : Y.Nonempty) (hYsmall : Y.card < s) (hD : s ≤ D.card)
    (hjoin : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d) (hno : ¬ HasCM G s) :
    ∃ A ⊆ X, ∃ B ⊆ D, A.card+B.card < s-Y.card ∧
      ∀ x ∈ X, ∀ d ∈ D, G.Adj x d → x ∈ A ∨ d ∈ B := by
  classical
  let neighbors : V → Finset V := fun x => D.filter (G.Adj x)
  have hbound : ∀ P : Finset (V×V),
      (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ neighbors p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q) → P.card < s-Y.card := by
    intro P hP huniq
    by_contra! hlarge
    obtain ⟨Q,hQP,hQcard⟩ := exists_subset_card_eq hlarge
    have hQ : ∀ p ∈ Q, p.1 ∈ X ∧ p.2 ∈ D ∧ G.Adj p.1 p.2 := by
      intro p hp
      have hh := hP p (hQP hp)
      exact ⟨hh.1,(mem_filter.mp hh.2).1,(mem_filter.mp hh.2).2⟩
    have hsum : Y.card+Q.card=s := by omega
    have hcm := HasCM.of_bipartite_family_and_complete_join G X Y D Q
      hXY hXD hYD hY hQ
      (fun p hp q hq h => huniq p (hQP hp) q (hQP hq) h)
      hjoin (by omega)
    rw [hsum] at hcm
    exact hno hcm
  obtain ⟨A,hAX,B₀,hcover,hcard⟩ := finite_konig_cover X neighbors (s-Y.card) hbound
  refine ⟨A,hAX,B₀∩D,inter_subset_right,?_,?_⟩
  · have hh := card_le_card (inter_subset_left (s₁ := B₀) (s₂ := D))
    omega
  · intro x hx d hd hxd
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (mem_inter.mpr
        ⟨hcover x hx ha (mem_filter.mpr ⟨hd,hxd⟩),hd⟩)

end MatchingStability

#print axioms MatchingStability.HasCM.of_bipartite_family_and_complete_join
#print axioms MatchingStability.cover_extra_edges_beside_complete_join
