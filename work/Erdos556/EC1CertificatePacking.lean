import EC1TerminalCertificates
import EC1BalancedPacking
import EC1GreenPacking

/-!
Graph-level discharge of the finite balanced and green-path certificates.
New proofs developed by @fqlx for the EC1 terminal cases of Erdős 556.
-/

open SimpleGraph Finset EC1TerminalCertificates

namespace EC1CertificatePacking

private theorem pairColour_symm (a b : Fin 4) : pairColour a b=pairColour b a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem deficit_le_two (d a : Fin 4) : deficit d a ≤ 2 := by
  unfold deficit
  split <;> omega

private theorem oriented_balanced_certificate
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (h : BalancedCertificate d L) :
    ∃ (a b : Fin 4) (S T : Finset (Fin 4)),
      a≠b ∧ b≠d ∧ Disjoint S T ∧ S.card=deficit d a ∧ T.card=deficit d b ∧
      (∀x ∈ S,L x b (pairColour a b)) ∧ (∀x ∈ T,L x a (pairColour a b)) := by
  obtain ⟨a,b,S,T,hab,hST,hS,hT,hLS,hLT⟩ := h
  by_cases hb : b≠d
  · exact ⟨a,b,S,T,hab,hb,hST,hS,hT,hLS,hLT⟩
  · have hbd : b=d := by simpa using hb
    refine ⟨b,a,T,S,hab.symm,?_,hST.symm,hT,hS,?_,?_⟩
    · exact fun he=>hab (he.trans hbd.symm)
    · simpa only [pairColour_symm b a] using hLT
    · simpa only [pairColour_symm b a] using hLS

private theorem mapped_disjoint {V : Type*} [DecidableEq V]
    (f : Fin 4 ↪ V) (S : Finset (Fin 4)) (X : Finset V)
    (h : ∀i,f i ∉ X) : Disjoint (S.map f) X := by
  apply Finset.disjoint_left.mpr
  intro v hv hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  exact h i hx

private theorem mapped_pair_disjoint {V : Type*} [DecidableEq V]
    (f : Fin 4 ↪ V) (S T : Finset (Fin 4)) (h : Disjoint S T) :
    Disjoint (S.map f) (T.map f) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,hiv⟩ := mem_map.mp hv
  obtain ⟨j,hj,hjv⟩ := mem_map.mp hw
  have hij : i=j := f.injective (hiv.trans hjv.symm)
  exact Finset.disjoint_left.mp h hi (hij.symm ▸ hj)

/-- A finite balanced certificate gives an actual monochromatic even cycle.
The certificate is oriented so that its second block has deficit one. -/
theorem cycle_of_balanced_certificate {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (X A : Fin 4 → Finset V) (f : Fin 4 ↪ V)
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=>Disjoint (X a) (X b)))
    (hf : ∀r a,f r ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+deficit d a)
    (hcross : ∀a b,a≠b → ∀u ∈ A a,∀v ∈ A b,(c (pairColour a b)).Adj u v)
    (hholes : ∀a b,a≠b → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun z=>¬(c (pairColour a b)).Adj x z)).card ≤ 12)
    (hL : ∀r a i,L r a i → 4 ≤ ((A a).filter (fun z=>(c i).Adj (f r) z)).card)
    (hcert : BalancedCertificate d L) :
    ∃i,cycleGraph (2*m) ⊑ c i := by
  classical
  obtain ⟨a,b,S,T,hab,hbd,hST,hScard,hTcard,hLS,hLT⟩ :=
    oriented_balanced_certificate d L hcert
  have houtside (r) : f r ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hf r a h
    · exact hf r b h
  refine ⟨pairColour a b,?_⟩
  apply EC1GraphPacking.cycle_of_balanced_parts (c (pairColour a b))
    (X a) (X b) (A a) (A b) (S.map f) (T.map f) hm (hAX a) (hAX b)
    (hXY hab) (mapped_disjoint f S _ houtside) (mapped_disjoint f T _ houtside)
    (mapped_pair_disjoint f S T hST) (hE a) (hE b)
  · rw [card_map,hScard]
    exact deficit_le_two d a
  · rw [card_map,hTcard]
    simp [deficit,hbd]
  · rw [card_map,hScard]
    exact hsize a
  · rw [card_map,hTcard]
    exact hsize b
  · exact hcross a b hab
  · exact hholes a b hab
  · intro y hy
    simpa only [pairColour_symm b a] using hholes b a hab.symm y hy
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    exact hL r b _ (hLS r hr)
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hy
    exact hL r a _ (hLT r hr)

/-- If the first two colours have at most three neighbors each, at most six
vertices can fail to be neighbors in the third colour. -/
theorem holes_third_colour {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (B : Finset V) (v : V)
    (hcover : ∀z ∈ B,(c 0).Adj v z ∨ (c 1).Adj v z ∨ (c 2).Adj v z)
    (h0 : (B.filter (fun z=>(c 0).Adj v z)).card ≤ 3)
    (h1 : (B.filter (fun z=>(c 1).Adj v z)).card ≤ 3) :
    (B.filter (fun z=>¬(c 2).Adj v z)).card ≤ 6 := by
  classical
  have hsub : B.filter (fun z=>¬(c 2).Adj v z) ⊆
      B.filter (fun z=>(c 0).Adj v z) ∪ B.filter (fun z=>(c 1).Adj v z) := by
    intro z hz
    have hzB := (mem_filter.mp hz).1
    rcases hcover z hzB with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hzB,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hzB,h⟩)
    · exact ((mem_filter.mp hz).2 h).elim
  have h := (card_le_card hsub).trans (card_union_le ..)
  omega

/-- Discharge a chosen green-path certificate using a prescribed green P3 in
its first core. The main proof may obtain that P3 from a clique or separately. -/
theorem cycle_of_green_certificate_witness {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (X A : Fin 4 → Finset V) (f : Fin 4 ↪ V)
    (d a b : Fin 4) (S : Finset (Fin 4))
    (L : Fin 4 → Fin 4 → Fin 3 → Prop) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=>Disjoint (X a) (X b)))
    (hf : ∀r a,f r ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+deficit d a)
    (hcross : ∀a b,a≠b → ∀u ∈ A a,∀v ∈ A b,(c (pairColour a b)).Adj u v)
    (hholes : ∀a b,a≠b → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun z=>¬(c (pairColour a b)).Adj x z)).card ≤ 12)
    (hL : ∀r a i,L r a i ↔ 4 ≤ ((A a).filter (fun z=>(c i).Adj (f r) z)).card)
    (hcover : ∀r a,∀z ∈ A a,(c 0).Adj (f r) z ∨ (c 1).Adj (f r) z ∨ (c 2).Adj (f r) z)
    (hab : a≠b) (hgreen : pairColour a b=2) (hbd : b≠d)
    (hScard : S.card=deficit d a+1)
    (hLS : ∀r ∈ S,¬L r b 0 ∧ ¬L r b 1)
    (P : Fin 3 ↪ V) (hPA : ∀i,P i ∈ A a)
    (hpath : ∀i : Fin 2,(c 2).Adj (P i.castSucc) (P i.succ)) :
    cycleGraph (2*m) ⊑ c 2 := by
  classical
  have houtside (r) : f r ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hf r a h
    · exact hf r b h
  apply EC1GraphPacking.cycle_of_green_parts_with_path (P:=P) (c 2)
    (X a) (X b) (A a) (A b) (S.map f) hm (hAX a) (hAX b) (hXY hab)
    (mapped_disjoint f S _ houtside) (hE a) (hE b)
  · rw [card_map,hScard]
    have := deficit_le_two d a
    omega
  · rw [card_map,hScard]
    have := hsize a
    omega
  · have h := hsize b
    simp only [deficit,if_neg hbd] at h
    omega
  · simpa only [hgreen] using hcross a b hab
  · simpa only [hgreen] using hholes a b hab
  · simpa only [pairColour_symm b a,hgreen] using hholes b a hab.symm
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    apply holes_third_colour c (A b) (f r) (hcover r b)
    · have h := (hLS r hr).1
      have hnot : ¬4 ≤ ((A b).filter (fun z=>(c 0).Adj (f r) z)).card :=
        fun hh=>h ((hL r b 0).mpr hh)
      omega
    · have h := (hLS r hr).2
      have hnot : ¬4 ≤ ((A b).filter (fun z=>(c 1).Adj (f r) z)).card :=
        fun hh=>h ((hL r b 1).mpr hh)
      omega
  · exact hPA
  · exact hpath

end EC1CertificatePacking

#print axioms EC1CertificatePacking.cycle_of_balanced_certificate
#print axioms EC1CertificatePacking.holes_third_colour
#print axioms EC1CertificatePacking.cycle_of_green_certificate_witness
