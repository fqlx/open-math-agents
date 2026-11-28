import UniversalMatchingStar
import Mathlib.Data.Option.Basic

/-!
Finite labels for a graph with universal head vertices and clique tails.
Tail labels are representatives from the original vertex type; their number
is unrestricted. New proof: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

noncomputable def starLeafLabel {V : Type*} (G : SimpleGraph V) (A : Set V)
    (v : V) : Option V := by
  classical
  exact if hv : v ∈ A then none else
    some ((((⊤ : G.Subgraph).deleteVerts A).coe.connectedComponentMk
      ⟨v,⟨by trivial,hv⟩⟩).out.val)

theorem star_leaf_form
    {V : Type*} (G : SimpleGraph V) (A : Set V)
    (hA : A ⊆ G.universalVerts)
    (hclique : ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
      ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp) :
    ∀ u v, G.Adj u v ↔ u ≠ v ∧
      (u ∈ A ∨ v ∈ A ∨ starLeafLabel G A u = starLeafLabel G A v) := by
  classical
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  intro u v
  constructor
  · intro huv
    refine ⟨huv.ne,?_⟩
    by_cases hu : u ∈ A
    · exact Or.inl hu
    by_cases hv : v ∈ A
    · exact Or.inr (Or.inl hv)
    right
    right
    let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,hu⟩⟩
    let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,hv⟩⟩
    have hxy : K.Adj x y :=
      Subgraph.deleteVerts_adj.mpr ⟨by trivial,hu,by trivial,hv,huv⟩
    have hc := ConnectedComponent.sound hxy.reachable
    simpa only [starLeafLabel,dif_neg hu,dif_neg hv] using
      congrArg (fun C : K.ConnectedComponent => some C.out.val) hc
  · rintro ⟨hne,hhead | hhead | hleaf⟩
    · exact hA hhead hne
    · exact (hA hhead hne.symm).symm
    · by_cases hu : u ∈ A
      · exact hA hu hne
      by_cases hv : v ∈ A
      · exact (hA hv hne.symm).symm
      let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,hu⟩⟩
      let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,hv⟩⟩
      have hval : (K.connectedComponentMk x).out.val =
          (K.connectedComponentMk y).out.val := by
        apply Option.some.inj
        simpa only [starLeafLabel,dif_neg hu,dif_neg hv] using hleaf
      have hout : (K.connectedComponentMk x).out = (K.connectedComponentMk y).out :=
        Subtype.ext hval
      have hc : K.connectedComponentMk x = K.connectedComponentMk y := by
        calc
          K.connectedComponentMk x = K.connectedComponentMk (K.connectedComponentMk x).out :=
            (K.connectedComponentMk x).out_eq.symm
          _ = K.connectedComponentMk (K.connectedComponentMk y).out := congrArg _ hout
          _ = K.connectedComponentMk y := (K.connectedComponentMk y).out_eq
      have hxy : K.Adj x y := hclique (K.connectedComponentMk x) rfl hc.symm
        (fun he => hne (congrArg Subtype.val he))
      exact Subgraph.coe_adj_sub _ _ _ hxy

end MatchingStability

#print axioms MatchingStability.star_leaf_form
