import EC1SpecialSets
import EC1CertificatePacking
import EC1FiniteTypes
import EC1RegularPartition

open Finset SimpleGraph

namespace EC1FiveExceptions

/-- The five-exception terminal case after the two doubled colors have been
renamed red and blue. The finite certificate supplies the final packing. -/
theorem cycle_of_normalized_five {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) (d : Fin 4) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hsize : ∀ j, m ≤ (T j).card+EC1TerminalCertificates.deficit d j)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12)
    (hred : (EC1SpecialSets.Star c W F 0).card=2)
    (hblue : (EC1SpecialSets.Star c W F 1).card=2)
    (hrb : Disjoint (EC1SpecialSets.Star c W F 0) (EC1SpecialSets.Star c W F 1)) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi => hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h => hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=>by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  obtain ⟨r₁,hr₁F,r₂,hr₂F,hrr,hr₁,hr₂⟩ :=
    EC1SpecialSets.double_star_witnesses c W F huniq 0 hred
  obtain ⟨b₁,hb₁F,b₂,hb₂F,hbb,hb₁,hb₂⟩ :=
    EC1SpecialSets.double_star_witnesses c W F huniq 1 hblue
  have hr₁S : r₁ ∈ EC1SpecialSets.Star c W F 0 := mem_filter.mpr ⟨hr₁F,0,hr₁⟩
  have hr₂S : r₂ ∈ EC1SpecialSets.Star c W F 0 := mem_filter.mpr ⟨hr₂F,1,hr₂⟩
  have hb₁S : b₁ ∈ EC1SpecialSets.Star c W F 1 := mem_filter.mpr ⟨hb₁F,0,hb₁⟩
  have hb₂S : b₂ ∈ EC1SpecialSets.Star c W F 1 := mem_filter.mpr ⟨hb₂F,1,hb₂⟩
  have hne₀₂ : r₁ ≠ b₁ := fun h => disjoint_left.mp hrb hr₁S (h.symm ▸ hb₁S)
  have hne₀₃ : r₁ ≠ b₂ := fun h => disjoint_left.mp hrb hr₁S (h.symm ▸ hb₂S)
  have hne₁₂ : r₂ ≠ b₁ := fun h => disjoint_left.mp hrb hr₂S (h.symm ▸ hb₁S)
  have hne₁₃ : r₂ ≠ b₂ := fun h => disjoint_left.mp hrb hr₂S (h.symm ▸ hb₂S)
  let val : Fin 4 → V := ![r₁,r₂,b₁,b₂]
  have hinj : Function.Injective val := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hrr hij).elim
    · exact (hne₀₂ hij).elim
    · exact (hne₀₃ hij).elim
    · exact (hrr hij.symm).elim
    · rfl
    · exact (hne₁₂ hij).elim
    · exact (hne₁₃ hij).elim
    · exact (hne₀₂ hij.symm).elim
    · exact (hne₁₂ hij.symm).elim
    · rfl
    · exact (hbb hij).elim
    · exact (hne₀₃ hij.symm).elim
    · exact (hne₁₃ hij.symm).elim
    · exact (hbb hij.symm).elim
    · rfl
  let f : Fin 4 ↪ V := ⟨val,hinj⟩
  let L : Fin 4 → Fin 4 → Fin 3 → Prop :=
    fun r a i => 4 ≤ ((W a).filter ((c i).Adj (f r))).card
  have hfF (r : Fin 4) : f r ∈ F := by fin_cases r <;> assumption
  have hfout : ∀ r a, f r ∉ T a := fun r a => hFout (f r) (hfF r) a
  have hLcover : ∀ r a, L r a 0 ∨ L r a 1 ∨ L r a 2 := by
    intro r a
    have hsum := EC1RegularPartition.colour_degree_sum c hcover hunique
      (W a) (f r) (hFW (f r) (hfF r) a)
    have hsize:=hcore a
    dsimp only [L]
    omega
  have hR1 : EC1TerminalCertificates.R1 L 0 := by
    exact hr₁
  have hR2 : EC1TerminalCertificates.R2 L 1 := by
    exact hr₂
  have hB1 : EC1TerminalCertificates.B1 L 2 := by
    exact hb₁
  have hB2 : EC1TerminalCertificates.B2 L 3 := by
    dsimp [EC1TerminalCertificates.B2,L,f,val]
    dsimp [EC1HubTypes.Special,EC1HubTypes.HubType,EC1HubTypes.typeBlocks] at hb₂
    tauto
  have hnotR1 : ¬ EC1TerminalCertificates.R1 L 1 := by
    intro h
    exact hrr (huniq (0,0) r₁ hr₁F r₂ hr₂F hr₁ h)
  have hnotR2 : ¬ EC1TerminalCertificates.R2 L 0 := by
    intro h
    exact hrr (huniq (0,1) r₁ hr₁F r₂ hr₂F h hr₂)
  have hnotB1 : ¬ EC1TerminalCertificates.B1 L 3 := by
    intro h
    exact hbb (huniq (1,0) b₁ hb₁F b₂ hb₂F hb₁ h)
  have hnotB2 : ¬ EC1TerminalCertificates.B2 L 2 := by
    intro h
    have h' : EC1HubTypes.Special c W (1,1) b₁ := by
      dsimp [EC1TerminalCertificates.B2,L,f,val] at h
      dsimp [EC1HubTypes.Special,EC1HubTypes.HubType,EC1HubTypes.typeBlocks]
      tauto
    exact hbb (huniq (1,1) b₁ hb₁F b₂ hb₂F h' hb₂)
  have hcert := EC1TerminalCertificates.five_exception_certificate_uncanonical
    d L hLcover hR1 hR2 hB1 hB2 hnotR1 hnotR2 hnotB1 hnotB2
  have hclique : ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, u ≠ v → (c 2).Adj u v := by
    apply EC1SpecialSets.clique_of_other_stars_double c W F m (by omega)
      hcore hWdis hjoin hno hFW hcover 2
    intro i hi
    fin_cases i
    · exact hred
    · exact hblue
    · exact (hi rfl).elim
  have hjoin' : ∀ a b, a ≠ b → ∀ u ∈ W a, ∀ v ∈ W b,
      (c (EC1TerminalCertificates.pairColour a b)).Adj u v := hjoin
  have hholes' : ∀ a b, a ≠ b → ∀ x ∈ T a\W a,
      ((W b).filter (fun z => ¬ (c (EC1TerminalCertificates.pairColour a b)).Adj x z)).card ≤ 12 := by
    intro a b hab x hx
    exact hholes a x hx b hab.symm
  rcases hcert with hbal | ⟨a,b,S,hab,hgreen,hbd,hS,hLS⟩
  · exact hbad (EC1CertificatePacking.cycle_of_balanced_certificate c T W f d L
      (by omega) hWT (fun _ _ hij => hTdis _ _ hij) hfout hextras hsize hjoin' hholes'
      (fun _ _ _ h=>h) hbal)
  · obtain ⟨P₀⟩ : Nonempty (Fin 3 ↪ W a) := Function.Embedding.nonempty_of_card_le
      (by simpa using (show 3 ≤ (W a).card by have h:=hcore a; omega))
    let P : Fin 3 ↪ V := ⟨fun i => (P₀ i).val,Subtype.val_injective.comp P₀.injective⟩
    have hPA : ∀ i, P i ∈ W a := fun i => (P₀ i).property
    have hP : ∀ i : Fin 2, (c 2).Adj (P i.castSucc) (P i.succ) := by
      intro i
      apply hclique a _ (hPA _) _ (hPA _)
      intro he
      have h := congrArg Fin.val (P.injective he)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    apply hno 2
    apply EC1CertificatePacking.cycle_of_green_certificate_witness c T W f d a b S L
      (by omega) hWT (fun _ _ hij=>hTdis _ _ hij) hfout hextras hsize hjoin' hholes'
      (fun _ _ _=>Iff.rfl) ?_ hab hgreen hbd hS hLS P hPA hP
    intro r a z hz
    obtain ⟨i,hi⟩ := hcover (f r) z (fun he=>hFW (f r) (hfF r) a (he.symm ▸ hz))
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

#print axioms cycle_of_normalized_five

end EC1FiveExceptions
