import EC1ExactCores
import EC1Parameters

open Finset SimpleGraph

namespace EC1CoreReduction

/-- Fixed-constant density cleaning, followed by deletion of the endpoints of
all possible wrong-color cross edges.  The global exceptional set has size
at most `errorBudget m`; the final six prescribed joins are complete. -/
theorem exact_cores {V : Type*} [Fintype V] [DecidableEq V]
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
    (hcolour : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hno : ∀ k, ¬ cycleGraph (2*m) ⊑ c k) :
    ∃ K : Fin 4 → Finset V,
      (∀ i, K i ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i, m ≤ (K i).card + EC1Parameters.errorBudget m) ∧
      (∀ i, m/2+8 ≤ (K i).card) ∧
      (univ \ univ.biUnion K).card ≤ EC1Parameters.errorBudget m ∧
      ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j,
        (c (EC1Pattern.pairColour i j)).Adj x y := by
  classical
  let d := EC1Parameters.cleaningThreshold m
  let e := EC1Parameters.errorBudget m
  have hconst := EC1Parameters.fixed_constants m hm
  have hbig : 1000*e ≤ m := hconst.2.1
  have hslack : m/2+2*d+2+e ≤ m := hconst.2.2.2.1
  have he : e = 12*d+24 := rfl
  have hupper : ∀ i, (W i).card ≤ 2*m := by
    intro i
    have hu := EC1Parameters.block_upper_nat hm hα (fun j => (W j).card) hsum hlower i
    change (W i).card ≤ m+3*d at hu
    omega
  have hbad : ∀ i j, i ≠ j →
      ((W i).filter (fun x => d < ((W j).filter
        (fun y => ¬ (c (EC1Pattern.pairColour i j)).Adj x y)).card)).card ≤ d := by
    intro i j hij
    exact EC1Cleaning.bad_card_le_of_dense (c (EC1Pattern.pairColour i j))
      (W i) (W j) d α
      (EC1Parameters.density_budget hm (hupper i) (hupper j) hα) (hdense i j hij)
  obtain ⟨L,hLW,hLcard,hLholes⟩ :=
    EC1Cleaning.four_block_degree_cleaning c EC1Pattern.pairColour W d hbad
  have hLdis : ∀ i j, i ≠ j → Disjoint (L i) (L j) :=
    fun i j hij => (hdis i j hij).mono (hLW i) (hLW j)
  have hLsize : ∀ i, m/2+2*d+2 ≤ (L i).card := by
    intro i
    have hl := hlower i
    have hd := EC1Parameters.alpha_mul_le_threshold m hm α hα
    have hc := hLcard i
    have hcR : ((W i).card : ℝ) ≤ (L i).card+3*(d : ℝ) := by exact_mod_cast hc
    have hlR : (m : ℝ) ≤ (L i).card+4*(d : ℝ) := by nlinarith
    have hlN : m ≤ (L i).card+4*d := by exact_mod_cast hlR
    omega
  obtain ⟨E,hE,hLE,hjoin⟩ := EC1ExactCores.delete_twenty_four c L m d (by omega)
    hLdis hLsize hLholes hcolour hno
  let K : Fin 4 → Finset V := fun i => L i \ E
  have hKL : ∀ i, K i ⊆ L i := fun _ => sdiff_subset
  have hKW : ∀ i, K i ⊆ W i := fun i => (hKL i).trans (hLW i)
  have hKsize : ∀ i, m ≤ (K i).card+e := by
    intro i
    apply EC1Parameters.cleaned_core_size hm hα (hlower i)
    have h1 := hLcard i
    have h2 := hLE i
    change (L i).card ≤ (K i).card+24 at h2
    change (W i).card ≤ (K i).card+3*d+24
    omega
  have hLsum : ∑ i, (W i).card ≤ (∑ i, (L i).card)+12*d := by
    calc
      ∑ i, (W i).card ≤ ∑ i, ((L i).card+3*d) := sum_le_sum (fun i _ => hLcard i)
      _ = (∑ i, (L i).card)+12*d := by rw [sum_add_distrib]; simp; omega
  have hLunion : (univ.biUnion L).card = ∑ i, (L i).card := by
    apply card_biUnion
    intro i hi j hj hij
    exact hLdis i j hij
  have hLoutside : (univ \ univ.biUnion L).card ≤ 12*d := by
    have hc := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion L))
    rw [card_univ,hV,hLunion] at hc
    rw [hsum] at hLsum
    omega
  have hsub : univ \ univ.biUnion K ⊆ (univ \ univ.biUnion L) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hxL
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxL
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,hxE⟩⟩)
  have hKoutside : (univ \ univ.biUnion K).card ≤ e := by
    have hc := (card_le_card hsub).trans (card_union_le ..)
    omega
  refine ⟨K,hKW,?_,hKsize,?_,hKoutside,hjoin⟩
  · exact fun i j hij => (hdis i j hij).mono (hKW i) (hKW j)
  · intro i
    have h := hKsize i
    omega

#print axioms exact_cores

end EC1CoreReduction
