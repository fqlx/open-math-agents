import EC1BalancedPacking
import EC1Pattern

/-!
The four-exception terminal step: two distinct hubs of opposite types in one
colour choose a correctly coloured block pair, then singleton exceptional
sets complete the balanced packing. New proofs developed by @fqlx.
-/

open SimpleGraph Finset EC1Pattern

namespace EC1FourHubs

/-- The first of the two special types in a fixed colour. These are exactly
the R1, B1, G1 types in the paper's X,Y,Z,W convention. -/
def TypeOne (c : Fin 3) (H : Fin 4 → Prop) : Prop :=
  if c=0 then (H 0 ∧ H 2) ∨ (H 1 ∧ H 3)
  else (H 0 ∧ H 1) ∨ (H 2 ∧ H 3)

/-- The second special type, namely R2, B2, G2. -/
def TypeTwo (c : Fin 3) (H : Fin 4 → Prop) : Prop :=
  if c=2 then (H 0 ∧ H 2) ∨ (H 1 ∧ H 3)
  else (H 0 ∧ H 3) ∨ (H 1 ∧ H 2)

/-- All twelve colour/orientation cases choose opposite sides of a paired
block join. No graph-theoretic conclusion is assumed in this finite step. -/
theorem pair_of_opposite_types (c : Fin 3) (H K : Fin 4 → Prop)
    (hH : TypeOne c H) (hK : TypeTwo c K) :
    ∃a b : Fin 4,a≠b ∧ pairColour a b=c ∧ H b ∧ K a := by
  fin_cases c
  · change (H 0 ∧ H 2) ∨ (H 1 ∧ H 3) at hH
    change (K 0 ∧ K 3) ∨ (K 1 ∧ K 2) at hK
    rcases hH with ⟨h0,h2⟩ | ⟨h1,h3⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨3,2,by decide,by decide,h2,k3⟩
      · exact ⟨1,0,by decide,by decide,h0,k1⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨0,1,by decide,by decide,h1,k0⟩
      · exact ⟨2,3,by decide,by decide,h3,k2⟩
  · change (H 0 ∧ H 1) ∨ (H 2 ∧ H 3) at hH
    change (K 0 ∧ K 3) ∨ (K 1 ∧ K 2) at hK
    rcases hH with ⟨h0,h1⟩ | ⟨h2,h3⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨3,1,by decide,by decide,h1,k3⟩
      · exact ⟨2,0,by decide,by decide,h0,k2⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨0,2,by decide,by decide,h2,k0⟩
      · exact ⟨1,3,by decide,by decide,h3,k1⟩
  · change (H 0 ∧ H 1) ∨ (H 2 ∧ H 3) at hH
    change (K 0 ∧ K 2) ∨ (K 1 ∧ K 3) at hK
    rcases hH with ⟨h0,h1⟩ | ⟨h2,h3⟩
    · rcases hK with ⟨k0,k2⟩ | ⟨k1,k3⟩
      · exact ⟨2,1,by decide,by decide,h1,k2⟩
      · exact ⟨3,0,by decide,by decide,h0,k3⟩
    · rcases hK with ⟨k0,k2⟩ | ⟨k1,k3⟩
      · exact ⟨0,3,by decide,by decide,h3,k0⟩
      · exact ⟨1,2,by decide,by decide,h2,k1⟩

/-- Graph-level F=4 terminal packing. The conclusion uses just two of the
special vertices; the other two need not be included in the cycle. -/
theorem cycle_of_opposite_type_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 3)
    (X A : Fin 4 → Finset V) (u v : V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=>Disjoint (X a) (X b)))
    (huv : u≠v) (hu : ∀a,u ∉ X a) (hv : ∀a,v ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+1)
    (hcross : ∀a b,a≠b → pairColour a b=c → ∀x ∈ A a,∀y ∈ A b,G.Adj x y)
    (hholes : ∀a b,a≠b → pairColour a b=c → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun y=>¬G.Adj x y)).card ≤ 12)
    (hU : TypeOne c (fun a=>4 ≤ ((A a).filter (G.Adj u)).card))
    (hV : TypeTwo c (fun a=>4 ≤ ((A a).filter (G.Adj v)).card)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨a,b,hab,hcolour,huB,hvA⟩ := pair_of_opposite_types c _ _ hU hV
  have hcolour' : pairColour b a=c := (pairColour_symm b a).trans hcolour
  have huout : u ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hu a h
    · exact hu b h
  have hvout : v ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hv a h
    · exact hv b h
  apply EC1GraphPacking.cycle_of_balanced_parts G (X a) (X b) (A a) (A b) {u} {v}
    hm (hAX a) (hAX b) (hXY hab)
  · simpa using huout
  · simpa using hvout
  · simp [huv]
  · exact hE a
  · exact hE b
  · simp
  · simp
  · simpa using hsize a
  · simpa using hsize b
  · exact hcross a b hab hcolour
  · exact hholes a b hab hcolour
  · exact hholes b a hab.symm hcolour'
  · intro x hx
    rcases mem_singleton.mp hx with rfl
    exact huB
  · intro y hy
    rcases mem_singleton.mp hy with rfl
    exact hvA

end EC1FourHubs

#print axioms EC1FourHubs.pair_of_opposite_types
#print axioms EC1FourHubs.cycle_of_opposite_type_hubs
