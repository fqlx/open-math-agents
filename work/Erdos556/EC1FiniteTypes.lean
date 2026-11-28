import EC1TerminalCertificates

/-!
Finite colour-class counting and block normalization for EC1 terminal cases.
Credit: @fqlx. These helpers contain no graph-theoretic assumption beyond
the finite sets and link predicates displayed in their statements.
-/

open Finset

namespace EC1TerminalCertificates

theorem four_covered_has_double {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : 4 ≤ F.card)
    (hcap : ∀ i, (S i).card ≤ 2) : ∃ i, (S i).card = 2 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  by_cases e0 : (S 0).card = 2
  · exact ⟨0,e0⟩
  by_cases e1 : (S 1).card = 2
  · exact ⟨1,e1⟩
  exact ⟨2,by omega⟩

theorem six_covered_all_double {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : F.card = 6)
    (hcap : ∀ i, (S i).card ≤ 2) : ∀ i, (S i).card = 2 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have e0 : (S 0).card = 2 := by omega
  have e1 : (S 1).card = 2 := by omega
  have e2 : (S 2).card = 2 := by omega
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem five_covered_classification {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : F.card = 5)
    (hcap : ∀ i, (S i).card ≤ 2) (hnot : ¬ ∀ i, (S i).card = 2) :
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    ∃ σ : Equiv.Perm (Fin 3),
      (S (σ 0)).card = 2 ∧ (S (σ 1)).card = 2 ∧ (S (σ 2)).card = 1 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have hnot' : ¬ ((S 0).card = 2 ∧ (S 1).card = 2 ∧ (S 2).card = 2) := by
    rintro ⟨e0,e1,e2⟩
    apply hnot
    intro i
    fin_cases i <;> assumption
  have htotal : (S 0).card + (S 1).card + (S 2).card = 5 := by omega
  have h01 : Disjoint (S 0) (S 1) := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h := card_union_add_card_inter (S 0) (S 1)
    have h' := card_union_le (S 0 ∪ S 1) (S 2)
    rw [← hF,hcard] at h'
    omega
  have h012 : Disjoint (S 0 ∪ S 1) (S 2) := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h := card_union_add_card_inter (S 0 ∪ S 1) (S 2)
    rw [← hF,hcard,card_union_of_disjoint h01] at h
    omega
  have h02 := (disjoint_union_left.mp h012).1
  have h12 := (disjoint_union_left.mp h012).2
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim
  · by_cases e2 : (S 2).card = 1
    · exact ⟨Equiv.refl _,by simpa using (show (S 0).card=2 by omega),
        by simpa using (show (S 1).card=2 by omega),by simpa using e2⟩
    by_cases e1 : (S 1).card = 1
    · refine ⟨Equiv.swap 1 2,?_,?_,?_⟩
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
        omega
      · simpa using (show (S 2).card=2 by omega)
      · simpa using e1
    · refine ⟨Equiv.swap 0 2,?_,?_,?_⟩
      · simpa using (show (S 2).card=2 by omega)
      · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
        omega
      · simpa using (show (S 0).card=1 by omega)

def blockShiftFun (t i : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] t i

theorem blockShiftFun_involutive : ∀ t i, blockShiftFun t (blockShiftFun t i) = i := by
  decide

def blockShift (t : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := blockShiftFun t
  invFun := blockShiftFun t
  left_inv := blockShiftFun_involutive t
  right_inv := blockShiftFun_involutive t

theorem blockShift_pairColour : ∀ t a b,
    pairColour (blockShift t a) (blockShift t b) = pairColour a b := by
  decide

theorem R1_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    R1 (fun v a c => L v (blockShift t a) c) x ↔ R1 L x := by
  fin_cases t <;> simp [R1,blockShift,blockShiftFun] <;> tauto

theorem R2_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    R2 (fun v a c => L v (blockShift t a) c) x ↔ R2 L x := by
  fin_cases t <;> simp [R2,blockShift,blockShiftFun] <;> tauto

theorem B1_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    B1 (fun v a c => L v (blockShift t a) c) x ↔ B1 L x := by
  fin_cases t <;> simp [B1,blockShift,blockShiftFun] <;> tauto

theorem B2_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    B2 (fun v a c => L v (blockShift t a) c) x ↔ B2 L x := by
  fin_cases t <;> simp [B2,blockShift,blockShiftFun] <;> tauto

theorem certificate_transport
    (e : Equiv.Perm (Fin 4)) (he : ∀ a b, pairColour (e a) (e b) = pairColour a b)
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (h : BalancedCertificate (e.symm d) (fun v a c => L v (e a) c) ∨
      GreenPathCertificate (e.symm d) (fun v a c => L v (e a) c)) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  have eqd (a : Fin 4) : e a = d ↔ a = e.symm d := by
    constructor
    · intro h
      simpa using congrArg e.symm h
    · rintro rfl
      exact e.apply_symm_apply d
  have hdef (a : Fin 4) : deficit (e.symm d) a = deficit d (e a) := by
    simp only [deficit,eqd]
  rcases h with ⟨a,b,S,T,hab,hST,hS,hT,hLS,hLT⟩ | ⟨a,b,S,hab,hgreen,hbd,hS,hL⟩
  · left
    refine ⟨e a,e b,S,T,fun h=>hab (e.injective h),hST,?_,?_,?_,?_⟩
    · exact hS.trans (hdef a)
    · exact hT.trans (hdef b)
    · simpa only [he] using hLS
    · simpa only [he] using hLT
  · right
    refine ⟨e a,e b,S,fun h=>hab (e.injective h),?_,?_,?_,hL⟩
    · rw [he]
      exact hgreen
    · exact fun h => hbd ((eqd b).mp h)
    · rw [← hdef]
      exact hS

/-- The graph-level application can use either orientation of each red type;
the Klein-four block normalization is carried out entirely in this theorem. -/
theorem five_exception_certificate_uncanonical
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (hcover : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (hr1 : R1 L 0) (hr2 : R2 L 1) (hb1 : B1 L 2) (hb2 : B2 L 3)
    (hr2not : ¬ R1 L 1) (hr1not : ¬ R2 L 0)
    (hb2not : ¬ B1 L 3) (hb1not : ¬ B2 L 2) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  have normalized (t : Fin 4)
      (h10 : L 0 (blockShift t 0) 0) (h12 : L 0 (blockShift t 2) 0)
      (h20 : L 1 (blockShift t 0) 0) (h23 : L 1 (blockShift t 3) 0) :
      BalancedCertificate d L ∨ GreenPathCertificate d L := by
    apply certificate_transport (blockShift t) (blockShift_pairColour t) d L
    apply five_exception_certificate
      ((blockShift t).symm d) (fun v a c => L v (blockShift t a) c)
      (fun x a => hcover x (blockShift t a)) h10 h12 h20 h23
    · exact (B1_blockShift t L 2).mpr hb1
    · exact (B2_blockShift t L 3).mpr hb2
    · exact fun h => hr2not ((R1_blockShift t L 1).mp h)
    · exact fun h => hr1not ((R2_blockShift t L 0).mp h)
    · exact fun h => hb2not ((B1_blockShift t L 3).mp h)
    · exact fun h => hb1not ((B2_blockShift t L 2).mp h)
  rcases hr1 with ⟨h10,h12⟩ | ⟨h11,h13⟩
  · rcases hr2 with ⟨h20,h23⟩ | ⟨h21,h22⟩
    · exact normalized 0 h10 h12 h20 h23
    · exact normalized 2 h12 h10 h22 h21
  · rcases hr2 with ⟨h20,h23⟩ | ⟨h21,h22⟩
    · exact normalized 3 h13 h11 h23 h20
    · exact normalized 1 h11 h13 h21 h22

end EC1TerminalCertificates

#print axioms EC1TerminalCertificates.four_covered_has_double
#print axioms EC1TerminalCertificates.six_covered_all_double
#print axioms EC1TerminalCertificates.five_covered_classification
#print axioms EC1TerminalCertificates.five_exception_certificate_uncanonical
