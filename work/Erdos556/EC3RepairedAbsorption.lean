import EC3RepairedHamiltonian
import EC3SubsetSelection

/-!
Finite-set transport and vertex selection for the repaired EC3 clique-absorption
lemma. The exact missing assumption is `12 * Q.card ≤ A.card`.
Credit: @fqlx; the repaired configuration and surrounding EC3 reduction are
based on PR14987 by @tgg6956g2z-bot, with its false original H3 corrected.
-/

open SimpleGraph Finset

namespace EC3RepairedAbsorption

theorem cycle_of_exact_core {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hsum : A.card+Q.card+D.card=2*m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card+10*d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9*m ≤ 10*A.card) (hQsize : 12*Q.card ≤ A.card)
    (hTsize : m+10*d ≤ A.card+Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let S := A ∪ Q ∪ D
  have hAS : A ⊆ S := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hQS : Q ⊆ S := fun x hx => mem_union_left _ (mem_union_right _ hx)
  have hDS : D ⊆ S := fun x hx => mem_union_right _ hx
  have hD₀S : D₀ ⊆ S := hD₀D.trans hDS
  have hScard : S.card=2*m := by
    rw [show S.card=(A∪Q).card+D.card from card_union_of_disjoint (disjoint_union_left.mpr ⟨hAD,hQD⟩),
      card_union_of_disjoint hAQ,hsum]
  let lift (X : Finset V) : Finset S := X.subtype (fun x => x∈S)
  have mem_lift (X : Finset V) (x : S) : x∈lift X ↔ x.val∈X := by
    simp only [lift,Finset.mem_subtype]
  have card_lift (X : Finset V) (hX : X⊆S) : (lift X).card=X.card := by
    rw [Finset.card_subtype,filter_eq_self.mpr hX]
  have card_filter (X : Finset V) (hX : X⊆S) (P : V→Prop) [DecidablePred P] :
      ((lift X).filter (fun x : S => P x.val)).card=(X.filter P).card := by
    have he : (lift X).filter (fun x : S => P x.val)=lift (X.filter P) := by
      ext x
      simp only [mem_filter,mem_lift]
    rw [he,card_lift _ ((filter_subset ..).trans hX)]
  have disj_lift {X Y : Finset V} (h : Disjoint X Y) : Disjoint (lift X) (lift Y) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((mem_lift _ _).mp hx) ((mem_lift _ _).mp hy)
  let H := G.induce (S : Set V)
  have hcard : Fintype.card S=2*m := by simpa using hScard
  have hham : H.IsHamiltonian := by
    apply EC3RepairedHamiltonian.hamiltonian_repaired_core m d H
      (lift A) (lift Q) (lift D₀) (lift D) hm hd hmd hcard
    · intro x
      have hx : x.val∈S := x.property
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inl ((mem_lift _ _).mpr hx)
        · exact Or.inr (Or.inl ((mem_lift _ _).mpr hx))
      · exact Or.inr (Or.inr ((mem_lift _ _).mpr hx))
    · simpa only [card_lift A hAS,card_lift Q hQS,card_lift D hDS] using hsum
    · exact disj_lift hAQ
    · exact disj_lift hAD
    · exact disj_lift hQD
    · intro x hx
      exact (mem_lift _ _).mpr (hD₀D ((mem_lift _ _).mp hx))
    · simpa only [card_lift D hDS,card_lift D₀ hD₀S] using hDsize
    · intro x hx y hy hne
      exact hclique _ ((mem_lift _ _).mp hx) _ ((mem_lift _ _).mp hy)
        (fun he => hne (Subtype.ext he))
    · simpa only [card_lift A hAS] using hAsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hQsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hTsize
    · intro q hq
      have h := hQdeg q.val ((mem_lift _ _).mp hq)
      change (lift A).card ≤ 3*((lift A).filter (fun x => G.Adj q.val x.val)).card ∧
        ((lift D₀).filter (fun x => ¬G.Adj q.val x.val)).card ≤ d
      rw [card_lift A hAS,
        card_filter A hAS (fun y => G.Adj q.val y),
        card_filter D₀ hD₀S (fun y => ¬G.Adj q.val y)]
      exact h
    · intro x hx
      have h := hD₀deg x.val ((mem_lift _ _).mp hx)
      change ((lift Q).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d ∧
        ((lift A).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d
      rw [card_filter Q hQS (fun y => ¬G.Adj x.val y),
        card_filter A hAS (fun y => ¬G.Adj x.val y)]
      exact h
    · intro x hx
      have h := hDdeg x.val ((mem_lift _ _).mp hx)
      change (lift A).card ≤ 4*((lift A).filter (fun y => G.Adj x.val y.val)).card
      rw [card_lift A hAS,card_filter A hAS (fun y => G.Adj x.val y)]
      exact h
  obtain ⟨z,p,hp⟩ := hham (by change Fintype.card S ≠ 1; omega)
  have hc : cycleGraph (2*m) ⊑ H :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨z,p,hp.isCycle,hp.length_eq.trans hcard⟩
  exact hc.trans (Embedding.induce (G:=G) (S : Set V)).isContained

theorem repaired_clique_absorption {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀⊆D) (hDsize : D.card≤D₀.card+10*d)
    (hclique : ∀ x∈A,∀ y∈A,x≠y→G.Adj x y)
    (hAsize : 9*m≤10*A.card) (hQsize : 12*Q.card≤A.card)
    (htotal : 2*m≤A.card+Q.card+D.card)
    (hTsize : m+10*d≤A.card+Q.card)
    (hQdeg : ∀q∈Q,A.card≤3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y=>¬G.Adj q y)).card≤d)
    (hD₀deg : ∀x∈D₀,(Q.filter (fun y=>¬G.Adj x y)).card≤d ∧
      (A.filter (fun y=>¬G.Adj x y)).card≤d)
    (hDdeg : ∀x∈D,A.card≤4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  by_cases ha : 2*m≤A.card
  · obtain ⟨e⟩ : Nonempty (Fin (2*m) ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
    let f : cycleGraph (2*m) →g G := ⟨fun i=>(e i).val,by
      intro i j hij
      exact hclique _ (e i).property _ (e j).property
        (fun he=>hij.ne (e.injective (Subtype.ext he)))⟩
    exact ⟨⟨f,Subtype.val_injective.comp e.injective⟩⟩
  · obtain ⟨Q',D₀',D',hQ',hD₀',hD₀D',hD',hsum,hleft,hbad⟩ :=
      EC3SubsetSelection.exists_trimmed_blocks m d A Q D₀ D
        (by omega) (by omega) hD₀D htotal hTsize hDsize
    apply cycle_of_exact_core m d G A Q' D₀' D' hm hd hmd hsum
      (hAQ.mono_right hQ') (hAD.mono_right hD') (hQD.mono hQ' hD')
      hD₀D' hbad hclique hAsize
    · exact (Nat.mul_le_mul_left 12 (card_le_card hQ')).trans hQsize
    · exact hleft
    · intro q hq
      have h := hQdeg q (hQ' hq)
      exact ⟨h.1,(card_le_card (filter_subset_filter _ hD₀')).trans h.2⟩
    · intro x hx
      have h := hD₀deg x (hD₀' hx)
      exact ⟨(card_le_card (filter_subset_filter _ hQ')).trans h.1,h.2⟩
    · intro x hx
      exact hDdeg x (hD' hx)

end EC3RepairedAbsorption

#print axioms EC3RepairedAbsorption.cycle_of_exact_core
#print axioms EC3RepairedAbsorption.repaired_clique_absorption
