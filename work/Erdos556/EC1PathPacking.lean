import EC1PartPacking

/-!
Packing around an arbitrary prescribed internal path in the EC1 main cases.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

/-- The main path-packing interface. Small designated sets are placed first;
twelve suitable neighbors for each suffice, while ordinary exceptions use
the much larger nearly-complete neighborhoods of the cores. -/
theorem cycle_of_path_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e t : ℕ}
    (hm : 100*(e+6)+1000 ≤ m) (ht : t ≤ 2*e)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 6) (hTcard : T.card ≤ 6)
    (hXsize : m+t ≤ X.card+S.card) (hYsize : m-t ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hSdeg : ∀x ∈ S,12 ≤ (B.filter (fun z=>G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,12 ≤ (A.filter (fun a=>a ∉ Set.range P ∧ G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := T.card+(Y\B).card
  let b := m-t-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+6 := by dsimp [k]; omega
  have hlbound : l ≤ e+6 := by dsimp [l]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l+2*t ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hN : b+(S.card+(X\A).card)+(T.card+(Y\B).card)+t=m := by
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S T hb hk hl hAX hBY hXY hS hT hST
    hAcap hBcap P hPA hpath hcross
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=>G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    have h := hTdeg y hy
    omega
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=>G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=>G.Adj y a)
    dsimp [k,l,b] at *
    omega

/-- A convenient stronger-degree version measured before removing the path.
The path has at most `4*e+1` vertices, so the displayed lower bound leaves
at least twelve neighbors afterwards. -/
theorem cycle_of_path_parts_of_strong_degrees {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e t : ℕ}
    (hm : 100*(e+6)+1000 ≤ m) (ht : t ≤ 2*e)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 6) (hTcard : T.card ≤ 6)
    (hXsize : m+t ≤ X.card+S.card) (hYsize : m-t ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hSdeg : ∀x ∈ S,10*(e+6)+10 ≤ (B.filter (fun z=>G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,10*(e+6)+10 ≤ (A.filter (fun a=>G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  apply cycle_of_path_parts G X Y A B S T hm ht hAX hBY hXY hS hT hST hE hF
    hScard hTcard hXsize hYsize hcross hEholes hFholes P hPA hpath
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro y hy
    have h := hTdeg y hy
    have hloss := card_neighbors_avoiding_path A P (fun a=>G.Adj y a)
    omega

end EC1GraphPacking

#print axioms EC1GraphPacking.cycle_of_path_parts
#print axioms EC1GraphPacking.cycle_of_path_parts_of_strong_degrees
