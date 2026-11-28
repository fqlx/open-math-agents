import EC1FiveExceptions
import EC1BlockCounts
import EC1SpecialTransport
import EC1FourHubs

open Finset SimpleGraph

namespace EC1TerminalCase

theorem special_type_one {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (x : V)
    (hx : EC1HubTypes.Special c W (i,0) x) :
    EC1FourHubs.TypeOne i (fun a=>4 ≤ ((W a).filter ((c i).Adj x)).card) := by
  fin_cases i
  · exact hx
  · exact hx
  · rcases hx with ⟨h0,h1⟩ | ⟨h3,h2⟩
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h2,h3⟩

theorem special_type_two {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (x : V)
    (hx : EC1HubTypes.Special c W (i,1) x) :
    EC1FourHubs.TypeTwo i (fun a=>4 ≤ ((W a).filter ((c i).Adj x)).card) := by
  fin_cases i
  · exact hx
  · rcases hx with ⟨h0,h3⟩ | ⟨h2,h1⟩
    · exact Or.inl ⟨h0,h3⟩
    · exact Or.inr ⟨h1,h2⟩
  · rcases hx with ⟨h0,h2⟩ | ⟨h3,h1⟩
    · exact Or.inl ⟨h0,h2⟩
    · exact Or.inr ⟨h1,h3⟩

/-- The full five-exception case, including arbitrary names for the two
doubled colors and arbitrary location of the deficient block. -/
theorem cycle_of_five {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) (d : Fin 4) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v)
    (hFcard : F.card=5)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hsize : ∀ j, m ≤ (T j).card+EC1TerminalCertificates.deficit d j)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=>hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h=>hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=>by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  let S := EC1SpecialSets.Star c W F
  have hSunion : F = S 0∪S 1∪S 2 := EC1SpecialSets.star_union c W F hFspecial
  have hScap : ∀ i, (S i).card≤2 := EC1SpecialSets.star_card_le_two c W F huniq
  have hnot : ¬ ∀ i, (S i).card=2 := EC1SpecialSets.not_all_stars_double c W F m
    (by omega) hcore hWdis hjoin hno hFW hcover
  obtain ⟨hSdis,σ,hσ0,hσ1,_⟩ := EC1TerminalCertificates.five_covered_classification
    S F hSunion hFcard hScap hnot
  obtain ⟨π,hπ⟩ := EC1TerminalCertificates.colour_permutation_lifts σ
  have hπ' : ∀ a b, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b) := hπ
  let c' := fun i => c (σ i)
  let W' := fun a => W (π a)
  let T' := fun a => T (π a)
  have hStars (i : Fin 3) : EC1SpecialSets.Star c' W' F i=S (σ i) := by
    ext v
    simp only [S,EC1SpecialSets.Star,mem_filter]
    exact and_congr_right (fun _ => EC1HubTypes.exists_special_relabel c W σ π hπ' i v)
  have hcover' : ∀ x y : V, x ≠ y → ∃ k, (c' k).Adj x y := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hcover x y hxy
    exact ⟨σ.symm i,by simpa only [c',σ.apply_symm_apply] using hi⟩
  have hunique' : ∀ (i j : Fin 3) (x y : V),
      (c' i).Adj x y → (c' j).Adj x y → i=j := by
    intro i j x y hi hj
    exact σ.injective (hunique (σ i) (σ j) x y hi hj)
  have hsize' : ∀ a, m ≤ (T' a).card+EC1TerminalCertificates.deficit (π.symm d) a := by
    intro a
    have h:=hsize (π a)
    have heq : π a=d ↔ a=π.symm d := by
      constructor
      · intro h; simpa only [π.symm_apply_apply] using congrArg π.symm h
      · intro h; rw [h,π.apply_symm_apply]
    simpa only [T',EC1TerminalCertificates.deficit,heq] using h
  have hjoin' : ∀ a b, a ≠ b → ∀ x ∈ W' a, ∀ y ∈ W' b,
      (c' (EC1Pattern.pairColour a b)).Adj x y := by
    intro a b hab x hx y hy
    change (c (σ (EC1Pattern.pairColour a b))).Adj x y
    rw [← hπ' a b hab]
    exact hjoin (π a) (π b) (π.injective.ne hab) x hx y hy
  have hholes' : ∀ a, ∀ v ∈ T' a\W' a, ∀ b, b ≠ a →
      ((W' b).filter (fun w => ¬ (c' (EC1Pattern.pairColour a b)).Adj v w)).card ≤ 12 := by
    intro a v hv b hba
    change ((W (π b)).filter (fun w => ¬ (c (σ (EC1Pattern.pairColour a b))).Adj v w)).card ≤ 12
    rw [← hπ' a b hba.symm]
    exact hholes (π a) v hv (π b) (π.injective.ne hba)
  obtain ⟨i,hi⟩ := EC1FiveExceptions.cycle_of_normalized_five c' W' T' F (π.symm d) hm
    hcover' hunique' (fun a=>hWT (π a)) (fun a b hab=>hTdis (π a) (π b) (π.injective.ne hab))
    (fun v hv a=>hFout v hv (π a)) (fun a=>hcore (π a)) (fun a=>hextras (π a))
    hsize' hjoin' hholes'
    (by rw [hStars]; exact hσ0) (by rw [hStars]; exact hσ1)
    (by rw [hStars,hStars]; exact hSdis (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  exact hbad ⟨σ i,hi⟩

#print axioms cycle_of_five

/-- All terminal cases, when every enlarged block has fewer than `m` vertices.
The deficit sum forces exactly four, five or six special vertices. -/
theorem cycle_of_small_parts {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v)
    (hFcard : F.card≤6)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hcount : (∑ j, (T j).card)+F.card=4*m)
    (hsmall : ∀ j, (T j).card<m)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=>hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h=>hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=>by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  let S := EC1SpecialSets.Star c W F
  have hSunion : F=S 0∪S 1∪S 2 := EC1SpecialSets.star_union c W F hFspecial
  have hScap : ∀ i, (S i).card≤2 := EC1SpecialSets.star_card_le_two c W F huniq
  have hnot : ¬ ∀ i, (S i).card=2 := EC1SpecialSets.not_all_stars_double c W F m
    (by omega) hcore hWdis hjoin hno hFW hcover
  have hcount' : (T 0).card+(T 1).card+(T 2).card+(T 3).card+F.card=4*m := by
    simpa only [Fin.sum_univ_four,add_assoc] using hcount
  rcases EC1TerminalCertificates.terminal_block_sizes (fun j=>(T j).card) m F.card
    hsmall hcount' hFcard with ⟨hf,hsize⟩ | ⟨hf,d,hsize⟩ | hf
  · obtain ⟨i,hi⟩ := EC1TerminalCertificates.four_covered_has_double S F hSunion
      (by omega) hScap
    obtain ⟨x,hx,y,hy,hxy,hxT,hyT⟩ := EC1SpecialSets.double_star_witnesses c W F huniq i hi
    apply hno i
    apply EC1FourHubs.cycle_of_opposite_type_hubs (c i) i T W x y (by omega)
      hWT (fun _ _ hij=>hTdis _ _ hij) hxy (hFout x hx) (hFout y hy)
      hextras (fun j=>(hsize j).ge)
    · intro a b hab hcol u hu v hv
      simpa only [hcol] using hjoin a b hab u hu v hv
    · intro a b hab hcol v hv
      simpa only [hcol] using hholes a v hv b hab.symm
    · exact special_type_one c W i x hxT
    · exact special_type_two c W i y hyT
  · exact hbad (cycle_of_five c W T F d hm hcover hunique hWT hTdis hFout hFspecial
      hf hcore hextras (fun j=>(hsize j).ge) hjoin hholes)
  · exact hnot (EC1TerminalCertificates.six_covered_all_double S F hSunion hf hScap)

#print axioms cycle_of_small_parts

end EC1TerminalCase
