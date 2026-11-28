import EC1PartPacking

/-!
Green terminal-case packing with a prescribed internal three-vertex path.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

theorem cycle_of_green_parts_with_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y))
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e) (hScard : S.card ≤ 3)
    (hXsize : m+1 ≤ X.card+S.card) (hYsize : m-1 ≤ Y.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSholes : ∀x ∈ S,(B.filter (fun z=>¬G.Adj x z)).card ≤ 6)
    (P : Fin 3 ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin 2,G.Adj (P i.castSucc) (P i.succ)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := (Y\B).card
  let b := m-1-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+3 := by dsimp [k]; omega
  have hlbound : l ≤ e := hF
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l+2 ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hN : b+(S.card+(X\A).card)+((∅ : Finset V).card+(Y\B).card)+1=m := by
    simp only [card_empty,zero_add]
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S ∅ hb hk (by simpa [l] using hl)
    hAX hBY hXY hS (by simp) (by simp) (by simpa [l] using hAcap) hBcap
    P hPA hpath hcross
  · intro x hx
    have hbad := hSholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=>G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=>G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    simp at hy
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=>G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=>G.Adj y a)
    simp only [card_empty,zero_add]
    dsimp [k,l,b] at *
    omega

/-- A clique core provides the prescribed internal three-vertex path. -/
theorem cycle_of_green_parts_of_clique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y))
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e) (hScard : S.card ≤ 3)
    (hXsize : m+1 ≤ X.card+S.card) (hYsize : m-1 ≤ Y.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSholes : ∀x ∈ S,(B.filter (fun z=>¬G.Adj x z)).card ≤ 6)
    (hclique : ∀a ∈ A,∀z ∈ A,a≠z → G.Adj a z) :
    cycleGraph (2*m) ⊑ G := by
  classical
  have hEX := card_sdiff_add_card_eq_card hAX
  have hA3 : 3 ≤ A.card := by omega
  obtain ⟨p⟩ : Nonempty (Fin 3 ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA3)
  let P : Fin 3 ↪ V := ⟨fun i=>(p i).val,Subtype.val_injective.comp p.injective⟩
  apply cycle_of_green_parts_with_path G X Y A B S hm hAX hBY hXY hS hE hF
    hScard hXsize hYsize hcross hEholes hFholes hSholes P (fun i=>(p i).property)
  intro i
  apply hclique _ (p i.castSucc).property _ (p i.succ).property
  intro he
  have hv := congrArg Fin.val (P.injective he)
  simp only [Fin.val_castSucc,Fin.val_succ] at hv
  omega

end EC1GraphPacking

#print axioms EC1GraphPacking.cycle_of_green_parts_with_path
#print axioms EC1GraphPacking.cycle_of_green_parts_of_clique
