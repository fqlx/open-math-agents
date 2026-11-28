import ReducedMulticoloring
import FiniteExtremalPatterns
import IndexedDensityTransfer

/-!
Transport exclusive reduced colors through a vertex embedding and account
for discarded clusters and irregular pairs before lifting to host density.
Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

def TransportedExclusive {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) (u v : I) : Prop :=
  ∃ a b, f a = u ∧ f b = v ∧ Exclusive C k a b

noncomputable instance transportedExclusiveDecidable {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) :
    DecidableRel (TransportedExclusive f C k) := Classical.decRel _

theorem transported_failures_card
    {J I : Type*} [DecidableEq J] [DecidableEq I]
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J) (k : Fin 3) (A B : Finset J) :
    (((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2)).card =
      badExclusiveCount C k A B := by
  classical
  let F : J × J → I × I := fun p => (f p.1,f p.2)
  have hF : Function.Injective F := by
    intro a b hab
    exact Prod.ext (f.injective (congrArg Prod.fst hab))
      (f.injective (congrArg Prod.snd hab))
  have he : ((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2) =
      ((A.product B).filter (fun p => ¬ Exclusive C k p.1 p.2)).image F := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpAB,hpno⟩ := mem_filter.mp hp
      obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
      obtain ⟨a,ha,hfa⟩ := mem_image.mp hpA
      obtain ⟨b,hb,hfb⟩ := mem_image.mp hpB
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩,?_⟩
      · exact fun h => hpno ⟨a,b,hfa,hfb,h⟩
      · exact Prod.ext hfa hfb
    · intro himage
      obtain ⟨q,hq,rfl⟩ := mem_image.mp himage
      obtain ⟨hpAB,hpno⟩ := mem_filter.mp hq
      obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem f hpA,mem_image_of_mem f hpB⟩,?_⟩
      rintro ⟨a,b,ha,hb,hab⟩
      have ha' : a = q.1 := f.injective ha
      have hb' : b = q.2 := f.injective hb
      exact hpno (ha' ▸ hb' ▸ hab)
  rw [he,card_image_of_injective _ hF]
  rfl

theorem failures_extension_card_le
    {I : Type*} [DecidableEq I]
    (R : I → I → Prop) [DecidableRel R]
    (A B U W : Finset I) (e n : ℕ)
    (hA : (A \ U).card ≤ e) (hB : (B \ W).card ≤ e)
    (hAN : A.card ≤ n) (hBN : B.card ≤ n) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤
      ((U.product W).filter (fun p => ¬ R p.1 p.2)).card + 2 * e * n := by
  have hsub : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      ((U.product W).filter (fun p => ¬ R p.1 p.2)) ∪
      ((A \ U).product B ∪ A.product (B \ W)) := by
    intro p hp
    obtain ⟨hpAB,hpR⟩ := mem_filter.mp hp
    obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
    by_cases hpU : p.1 ∈ U
    · by_cases hpW : p.2 ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hpU,hpW⟩,hpR⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨hpA,mem_sdiff.mpr ⟨hpB,hpW⟩⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨hpA,hpU⟩,hpB⟩))
  have hnew : ((A \ U).product B ∪ A.product (B \ W)).card ≤ 2 * e * n := by
    calc
      _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
      _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp
      _ ≤ e * n + n * e := Nat.add_le_add (Nat.mul_le_mul hA hBN) (Nat.mul_le_mul hAN hB)
      _ = 2 * e * n := by ring
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

theorem transported_exclusive_host_density
    {V J I : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) {u v : I}
    (hex : TransportedExclusive f C k u v)
    (hreg : ∀ j, (c j).IsUniform η (parts u) (parts v)) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  obtain ⟨a,b,rfl,rfl,hex⟩ := hex
  have hab : a ≠ b := (C k).ne_of_adj hex.1
  have hfab : f a ≠ f b := fun h => hab (f.injective h)
  apply ReducedMulticoloring.exclusive_density c hc parts η d k hfab (hne _) (hne _)
    (hdis hfab) hreg
  intro j hj hjadj
  exact hex.2 j hj (hpres j a b hjadj)

theorem extended_host_density
    {V J I : Type*} [DecidableEq V] [DecidableEq J] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (hd : 0 ≤ d)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2 * w)
    (irregular : Finset (I × I))
    (hreg : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) (A₀ B₀ : Finset J) (A B : Finset I) (e : ℕ)
    (hA : (A \ A₀.image f).card ≤ e) (hB : (B \ B₀.image f).card ≤ e)
    (α : ℝ) (hα : 0 ≤ α)
    (hbudget : 2 * d * A.card * B.card +
      (badExclusiveCount C k A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card ≤
        α / 4 * A.card * B.card) :
    (1 - α) * ((A.biUnion parts).card : ℝ) * (B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter ((c k).Adj x)).card : ℝ) := by
  classical
  let fail := (A.product B).filter (fun p => ¬ TransportedExclusive f C k p.1 p.2)
  let bad := (A.product B).filter (fun p => p ∈ irregular ∨ p ∈ fail)
  have hbadsub : bad ⊆ A.product B := filter_subset _ _
  have hfail : fail.card ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
    have hh := failures_extension_card_le (TransportedExclusive f C k)
      A B (A₀.image f) (B₀.image f) e (Fintype.card I) hA hB (card_le_univ _) (card_le_univ _)
    simpa only [transported_failures_card] using hh
  have hbad : bad.card ≤ irregular.card + fail.card := by
    apply le_trans ?_ (card_union_le irregular fail)
    apply card_le_card
    intro p hp
    exact mem_union.mpr (mem_filter.mp hp).2
  apply CommonRegularity.lift_density_indexed_of_bad_pairs (c k) parts hdis hne w hw
    A B bad d α hd hα hbadsub
  · intro u hu v hv hnot
    have hab : (u,v) ∈ A.product B := mem_product.mpr ⟨hu,hv⟩
    have hnreg : (u,v) ∉ irregular :=
      fun h => hnot (mem_filter.mpr ⟨hab,Or.inl h⟩)
    have hex : TransportedExclusive f C k u v := by
      by_contra h
      have hf : (u,v) ∈ fail := mem_filter.mpr ⟨hab,h⟩
      exact hnot (mem_filter.mpr ⟨hab,Or.inr hf⟩)
    have hneq : u ≠ v := by
      obtain ⟨a,b,ha,hb,hex⟩ := hex
      intro huv
      have hab' := f.injective (ha.trans (huv.trans hb.symm))
      exact (C k).ne_of_adj hex.1 hab'
    exact transported_exclusive_host_density c hc parts η d hdis hne f C hpres k hex
      (hreg u v hneq hnreg)
  · have hfR : (fail.card : ℝ) ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
      exact_mod_cast hfail
    have hbR : (bad.card : ℝ) ≤ irregular.card + (fail.card : ℝ) := by exact_mod_cast hbad
    linarith

end MatchingStability

#print axioms MatchingStability.transported_failures_card
#print axioms MatchingStability.extended_host_density
