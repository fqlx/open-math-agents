import EC1CoreReduction
import EC1RegularPartition
import EC1PositiveCase
import EC1TerminalCase

open Finset SimpleGraph

namespace EC1Absorption

/-- Balanced EC1 absorption with conservative explicit constants. This
assembles the density cleaning, ordinary-vertex assignment, path packing,
and all four/five/six-exception terminal cases. -/
theorem finite_absorption {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 1000000000 ≤ m)
    (hV : Fintype.card V = 4*m)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsum : ∑ i, (W i).card = 4*m)
    (α : ℝ) (hα : α ≤ EC1Parameters.alpha0)
    (hlower : ∀ i, (1-α)*(m : ℝ) ≤ (W i).card)
    (hdense : ∀ i j, i ≠ j →
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c (EC1Pattern.pairColour i j)).Adj x)).card : ℝ))
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=>hbad ⟨i,hi⟩
  obtain ⟨K,hKW,hKdis,hKlower,hKsize,hKoutside,hjoin⟩ :=
    EC1CoreReduction.exact_cores c W m hm hV hdis hsum α hα hlower hdense hcover hno
  let e := EC1Parameters.errorBudget m
  let F := univ.filter (fun v => (∀ i, v ∉ K i) ∧ ∃ k, EC1HubTypes.Special c K k v)
  have hmPack : 100*(e+6)+1000 ≤ m := (EC1Parameters.fixed_constants m hm).2.2.2.2
  have hFcard : F.card≤6 := EC1HubTypes.special_union_card_le_six c K m (by omega)
    (fun i=>by have h:=hKsize i; omega) hKdis hjoin hno
  obtain ⟨T,hKT,hTdis,hTunion,hholes,hExtras⟩ :=
    EC1RegularPartition.exists_regular_partition c hcover hunique K
      (fun i=>by have h:=hKsize i; omega) hKdis
  have hFT : ∀ i, Disjoint F (T i) := by
    intro i
    apply Finset.disjoint_left.mpr
    intro v hvF hvT
    have hvU : v ∈ univ.biUnion T := mem_biUnion.mpr ⟨i,mem_univ _,hvT⟩
    rw [hTunion] at hvU
    exact (mem_sdiff.mp hvU).2 hvF
  have hFout : ∀ v ∈ F, ∀ j, v ∉ T j :=
    fun v hv j h=>Finset.disjoint_left.mp (hFT j) hv h
  have hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c K k v :=
    fun v hv=>(mem_filter.mp hv).2.2
  have hOutsideEq : univ.filter (fun v=>∀ i,v ∉ K i) = univ\univ.biUnion K := by
    ext v
    simp
  have hExtrasSum : (∑ i, (T i\K i).card) ≤ e := by
    rw [hOutsideEq] at hExtras
    exact hExtras.trans hKoutside
  have hExtraEach : ∀ i, (T i\K i).card ≤ e := by
    intro i
    apply le_trans ?_ hExtrasSum
    exact single_le_sum (fun j _=>Nat.zero_le ((T j\K j).card)) (mem_univ i)
  have hTcard : (univ.biUnion T).card = ∑ i, (T i).card := by
    apply card_biUnion
    intro i _ j _ hij
    exact hTdis i j hij
  have hTcount : (∑ i, (T i).card)+F.card=4*m := by
    have hc := card_sdiff_add_card_eq_card (subset_univ F)
    rw [← hTunion,hTcard,card_univ,hV] at hc
    exact hc
  by_cases htwo : ∃ a b, a ≠ b ∧ m ≤ (T a).card ∧ m ≤ (T b).card
  · obtain ⟨a,b,hab,ha,hb⟩ := htwo
    apply hno (EC1Pattern.pairColour a b)
    apply EC1GraphPacking.cycle_of_balanced_parts (c (EC1Pattern.pairColour a b))
      (T a) (T b) (K a) (K b) ∅ ∅ (by omega) (hKT a) (hKT b) (hTdis a b hab)
      (by simp) (by simp) (by simp) (hExtraEach a) (hExtraEach b)
      (by simp) (by simp) (by simpa using ha) (by simpa using hb) (hjoin a b hab)
    · intro x hx
      exact hholes a x hx b hab.symm
    · intro y hy
      simpa only [EC1Pattern.pairColour_symm b a] using hholes b y hy a hab
    · simp
    · simp
  · by_cases hbig : ∃ a, m ≤ (T a).card
    · obtain ⟨a,ha⟩ := hbig
      have hsmall : ∀ i : Fin 3, (T (EC1Pattern.partner i a)).card<m := by
        intro i
        by_contra! h
        exact htwo ⟨a,EC1Pattern.partner i a,(EC1Pattern.partner_ne i a).symm,ha,h⟩
      exact hbad (EC1PositiveCase.cycle_of_large_part c K T F hmPack hcover hunique
        hKT hTdis hFT hFcard hTcount hKlower hExtraEach hjoin hholes a ha hsmall)
    · have hsmall : ∀ a, (T a).card<m := by
        intro a
        by_contra! h
        exact hbig ⟨a,h⟩
      exact hbad (EC1TerminalCase.cycle_of_small_parts c K T F hmPack hcover hunique
        hKT hTdis hFout hFspecial hFcard hKsize hExtraEach hTcount hsmall hjoin hholes)

#print axioms finite_absorption

end EC1Absorption
