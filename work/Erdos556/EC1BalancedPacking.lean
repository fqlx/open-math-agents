import EC1PartPacking

/-!
Balanced two-block packing for EC1 terminal certificates.
New proof developed by @fqlx. The weak vertices on the second side number at
most one, so reserving the singleton path loses at most one of four neighbors.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

theorem cycle_of_balanced_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 2) (hTcard : T.card ≤ 1)
    (hXsize : m ≤ X.card+S.card) (hYsize : m ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSdeg : ∀x ∈ S,4 ≤ (B.filter (fun z=>G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,4 ≤ (A.filter (fun a=>G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := T.card+(Y\B).card
  let b := m-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+2 := by dsimp [k]; omega
  have hlbound : l ≤ e+1 := by dsimp [l]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hApositive : 0 < A.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hApositive
  let P : Fin (2*0+1) ↪ V := ⟨fun _=>a,fun i j _=>Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
  have hN : b+(S.card+(X\A).card)+(T.card+(Y\B).card)+0=m := by
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S T hb hk hl hAX hBY hXY hS hT hST
    (by simpa using hAcap) hBcap P (fun _=>ha) (fun i=>i.elim0) hcross
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=>G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    have hgood := hTdeg y hy
    have hloss := card_neighbors_avoiding_path A P (fun a=>G.Adj y a)
    omega
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=>G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=>G.Adj y a)
    dsimp [k,l,b] at *
    omega

end EC1GraphPacking

#print axioms EC1GraphPacking.cycle_of_balanced_parts
