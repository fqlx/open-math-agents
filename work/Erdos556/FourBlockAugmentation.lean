import ConnectedMatchingCore

/-!
Augment the four-block core by one outside vertex. The only new construction
is a matching in a complete join to a clique, with one prescribed outside
edge. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_join_clique_and_extra_edge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (m : ℕ)
    (hdis : Disjoint A B) (hA : A.card ≤ m) (hcard : A.card+B.card=2*m+1)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hclique : G.IsClique (B : Set V))
    (v w : V) (hvA : v ∉ A) (hvB : v ∉ B) (hw : w ∈ B) (hvw : G.Adj v w) :
    HasCM G (m+1) := by
  classical
  have hBerase : A.card ≤ (B.erase w).card := by
    have hc := card_erase_add_one hw
    omega
  obtain ⟨U,hUB,hUcard⟩ := exists_subset_card_eq hBerase
  have hUB' : U ⊆ B := hUB.trans (erase_subset w B)
  have hAU : Disjoint (A : Set V) (U : Set V) := by
    apply Set.disjoint_left.mpr
    intro x hxA hxU
    exact Finset.disjoint_left.mp hdis hxA (hUB' hxU)
  let f : (A : Set V) ≃ (U : Set V) := Fintype.equivOfCardEq (by simpa using hUcard.symm)
  obtain ⟨M₁,hM₁v,hM₁⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hAU f
    (fun x => hjoin x x.property (f x) (hUB' (f x).property))
  let R := B.erase w \ U
  have hRsub : R ⊆ B := sdiff_subset.trans (erase_subset w B)
  have hRcard : R.card=2*(m-A.card) := by
    have h1:=card_erase_add_one hw
    have h2:=card_sdiff_add_card_eq_card hUB
    change R.card+U.card=(B.erase w).card at h2
    omega
  have hReven : Even (R : Set V).ncard := by
    rw [show (R : Set V).ncard=R.card by simp,hRcard]
    exact even_two_mul _
  have hRclique : G.IsClique (R : Set V) :=
    fun x hx y hy hxy => hclique (hRsub hx) (hRsub hy) hxy
  obtain ⟨M₂,hM₂v,hM₂⟩ := (hRclique.even_iff_exists_isMatching (Set.toFinite _)).mp hReven
  have hMdisV : Disjoint M₁.verts M₂.verts := by
    rw [hM₁v,hM₂v]
    apply Set.disjoint_left.mpr
    intro x hx hxR
    rcases hx with hxA | hxU
    · exact Finset.disjoint_left.mp hdis hxA (hRsub hxR)
    · exact (mem_sdiff.mp hxR).2 hxU
  have hMdis : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts,hM₂.support_eq_verts]
    exact hMdisV
  let M := M₁ ⊔ M₂
  have hM : M.IsMatching := hM₁.sup hM₂ hMdis
  have hMv : M.verts = (A : Set V) ∪ (B.erase w : Set V) := by
    rw [show M.verts=M₁.verts∪M₂.verts from rfl,hM₁v,hM₂v]
    ext x
    simp only [Set.mem_union,mem_coe,R,mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.imp_right (fun hx=>hUB hx)
      · exact Or.inr h.1
    · rintro (ha | hb)
      · exact Or.inl (Or.inl ha)
      · by_cases hxU : x∈U
        · exact Or.inl (Or.inr hxU)
        · exact Or.inr ⟨hb,hxU⟩
  have hMcard : M.verts.ncard=2*m := by
    rw [hMv,← coe_union]
    simp only [Set.ncard_coe_finset]
    rw [card_union_of_disjoint (hdis.mono_right (erase_subset w B))]
    have h:=card_erase_add_one hw
    omega
  have hvM : v ∉ M.verts := by
    rw [hMv]
    rintro (h | h)
    · exact hvA h
    · exact hvB (mem_of_mem_erase h)
  have hwM : w ∉ M.verts := by
    rw [hMv]
    rintro (h | h)
    · exact Finset.disjoint_left.mp hdis h hw
    · exact notMem_erase w B h
  let E := G.subgraphOfAdj hvw
  have hE : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj hvw
  have hMEv : Disjoint M.verts E.verts := by
    rw [show E.verts=({v,w} : Set V) from rfl]
    apply Set.disjoint_left.mpr
    intro x hx hxE
    rcases hxE with h | h
    · exact hvM (h ▸ hx)
    · exact hwM (h ▸ hx)
  have hME : Disjoint M.support E.support := by
    rw [hM.support_eq_verts,hE.support_eq_verts]
    exact hMEv
  have hEcard : E.verts.ncard=2 := by
    change ({v,w} : Set V).ncard=2
    simp [hvw.ne]
  have hreach : ∀ x ∈ (M⊔E).verts, G.Reachable x w := by
    intro x hx
    change x∈M.verts ∨ x∈E.verts at hx
    rcases hx with hx | hx
    · rw [hMv] at hx
      rcases hx with hxA | hxB
      · exact (hjoin x hxA w hw).reachable
      · exact (hclique (mem_of_mem_erase hxB) hw (ne_of_mem_erase hxB)).reachable
    · change x=v ∨ x=w at hx
      rcases hx with rfl | rfl
      · exact hvw.reachable
      · exact Reachable.rfl
  refine ⟨M⊔E,hM.sup hE hME,?_,fun x hx y hy=>(hreach x hx).trans (hreach y hy).symm⟩
  rw [Subgraph.verts_sup,Set.ncard_union_eq hMEv,hMcard,hEcard]
  omega

/-- One outside vertex augments the odd four-block core to a connected
matching with one additional edge, in some color. -/
theorem FourBlockCore.augment
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (p : FourBlockCore c m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (v : V) (hv : v ∉ (p.X∪p.Y)∪(p.Z∪p.W)) :
    ∃ k, HasCM (c k) (m+1) := by
  classical
  have hW : m+1 ≤ p.W.card := by have h1:=p.cardZ; have h2:=p.cardZW; omega
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < p.W.card)
  have hvX : v ∉ p.X := fun h=>hv (mem_union_left _ (mem_union_left _ h))
  have hvY : v ∉ p.Y := fun h=>hv (mem_union_left _ (mem_union_right _ h))
  have hvZ : v ∉ p.Z := fun h=>hv (mem_union_right _ (mem_union_left _ h))
  have hvW : v ∉ p.W := fun h=>hv (mem_union_right _ (mem_union_right _ h))
  have hvw : v ≠ w := fun h=>hvW (h.symm ▸ hw)
  obtain ⟨k,hk⟩ := hcover v w hvw
  obtain ⟨i,rfl⟩ := p.colors.surjective k
  fin_cases i
  · refine ⟨p.colors 0,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 0)) p.Y p.W m
      (p.disjointSides.mono subset_union_right subset_union_right) p.cardY.ge hW
      p.redYW v w hvY hvW hw hk
  · refine ⟨p.colors 1,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 1)) p.X p.W m
      (p.disjointSides.mono subset_union_left subset_union_right) p.cardX.ge hW
      p.blueXW v w hvX hvW hw hk
  · refine ⟨p.colors 2,?_⟩
    by_cases hWlarge : m+2 ≤ p.W.card
    · exact HasCM.of_join_clique_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW p.cardZ p.cardZW p.greenZW (p.greenW hWlarge) v w hvZ hvW hw hk
    · have hZ : m ≤ p.Z.card := by have h:=p.cardZW; omega
      exact HasCM.of_complete_join_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW hZ hW p.greenZW v w hvZ hvW hw hk

#print axioms HasCM.of_join_clique_and_extra_edge
#print axioms FourBlockCore.augment

end MatchingStability
