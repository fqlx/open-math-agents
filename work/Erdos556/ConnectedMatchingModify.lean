import ConnectedMatchingSupport

open SimpleGraph Set

namespace MatchingStability

theorem reachable_mem_of_closed
    {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    {u v : V} (h : G.Reachable u v) (hu : u ∈ S) : v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | @cons u w v huw p ih => exact ih (hclosed u w hu huw)

theorem reachable_outside_modification
    {V : Type*} (G H : SimpleGraph V) (S : Set V)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    {u v : V} (h : H.Reachable u v) (hu : u ∉ S) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons u w v huw p ih =>
    have hG : G.Adj u w := (hchange u w huw).resolve_right (fun hw => hu hw.1)
    have hw : w ∉ S := fun hw => hu (hclosed w u hw hG.symm)
    exact hG.reachable.trans (ih hw)

/-- Adding arbitrary edges inside a closed set of fewer than `2s` vertices
cannot create a connected `s`-matching. -/
theorem no_hasCM_of_small_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (hno : ¬ HasCM G s) (hsmall : S.ncard < 2*s)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S)) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,hM,hsize,hcon⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,hu,huS⟩ := hin
    have hclosedH : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y hx hxy
      rcases hchange x y hxy with h | h
      · exact hclosed x y hx h
      · exact h.2
    have hMS : M.verts ⊆ S := fun v hv =>
      reachable_mem_of_closed H S hclosedH (hcon u hu v hv) huS
    have hb := Set.ncard_le_ncard hMS
    omega
  · have hout : ∀ u ∈ M.verts, u ∉ S := by simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} huv => (hchange u v (M.adj_sub huv)).resolve_right
        (fun h => hout u (M.edge_vert huv) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply hno
    refine ⟨N,hM,hsize,?_⟩
    exact fun u hu v hv =>
      reachable_outside_modification G H S hclosed hchange (hcon u hu v hv) (hout u hu)

def fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm.symm := by
    intro u v h
    rcases h with h | ⟨hne,hu,hv⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm,hv,hu⟩
  loopless.irrefl := by
    intro v h
    rcases h with h | h
    · exact G.irrefl h
    · exact h.1 rfl

theorem le_fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G ≤ fillInside G S := fun _ _ h => Or.inl h

/-- In a maximal graph without a connected `s`-matching, two different
components cannot both have fewer than `s` vertices. -/
theorem small_components_unique
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C D : G.ConnectedComponent)
    (hC : C.supp.ncard < s) (hD : D.supp.ncard < s) : C = D := by
  classical
  by_contra hCD
  let S := C.supp ∪ D.supp
  have hs : S.ncard < 2*s := by
    have hh := Set.ncard_union_le C.supp D.supp
    change (C.supp ∪ D.supp).ncard < 2*s
    omega
  have hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu huv
    rcases hu with hu | hu
    · exact Or.inl ((C.mem_supp_congr_adj huv).mp hu)
    · exact Or.inr ((D.mem_supp_congr_adj huv).mp hu)
  have hHno : ¬ HasCM (fillInside G S) s :=
    no_hasCM_of_small_closed_modification G (fillInside G S) s S hno hs hclosed
      (fun _ _ h => h.elim Or.inl (fun h => Or.inr h.2))
  have hH := hmax (fillInside G S) (le_fillInside G S) hHno
  obtain ⟨u,hu⟩ := C.nonempty_supp
  obtain ⟨v,hv⟩ := D.nonempty_supp
  have hne : u ≠ v := by
    intro he
    subst v
    exact hCD (hu.symm.trans hv)
  have hadj : (fillInside G S).Adj u v := Or.inr ⟨hne,Or.inl hu,Or.inr hv⟩
  rw [hH] at hadj
  exact hCD (hu.symm.trans ((ConnectedComponent.sound hadj.reachable).trans hv))

end MatchingStability

#print axioms MatchingStability.no_hasCM_of_small_closed_modification
#print axioms MatchingStability.small_components_unique
