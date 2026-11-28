import EC1Claim23

open Finset SimpleGraph

namespace EC1SpecialSets

def Star {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) : Finset V :=
  F.filter (fun v => ∃ t : Fin 2, EC1HubTypes.Special c W (i,t) v)

theorem star_subset {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) : Star c W F i ⊆ F :=
  filter_subset _ _

theorem star_union {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hF : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v) :
    F = Star c W F 0 ∪ Star c W F 1 ∪ Star c W F 2 := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨i,t⟩,hit⟩ := hF v hv
    have hs : v ∈ Star c W F i := mem_filter.mpr ⟨hv,t,hit⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hs)
    · exact mem_union_left _ (mem_union_right _ hs)
    · exact mem_union_right _ hs
  · intro hv
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · exact star_subset c W F 0 hv
      · exact star_subset c W F 1 hv
    · exact star_subset c W F 2 hv

theorem star_eq_pair_union {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) :
    Star c W F i = (F.filter (EC1HubTypes.Special c W (i,0))) ∪
      (F.filter (EC1HubTypes.Special c W (i,1))) := by
  ext v
  simp only [Star,mem_filter,mem_union]
  constructor
  · rintro ⟨hv,t,ht⟩
    fin_cases t
    · exact Or.inl ⟨hv,ht⟩
    · exact Or.inr ⟨hv,ht⟩
  · rintro (⟨hv,hvT⟩ | ⟨hv,hvT⟩)
    · exact ⟨hv,0,hvT⟩
    · exact ⟨hv,1,hvT⟩

theorem star_card_le_two {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hunique : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y)
    (i : Fin 3) : (Star c W F i).card ≤ 2 := by
  have hcap (t : Fin 2) : (F.filter (EC1HubTypes.Special c W (i,t))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hunique (i,t) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [star_eq_pair_union]
  have hc := card_union_le (F.filter (EC1HubTypes.Special c W (i,0)))
    (F.filter (EC1HubTypes.Special c W (i,1)))
  have h0:=hcap 0
  have h1:=hcap 1
  omega

theorem double_star_witnesses {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hunique : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y)
    (i : Fin 3) (hcard : (Star c W F i).card=2) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧
      EC1HubTypes.Special c W (i,0) x ∧ EC1HubTypes.Special c W (i,1) y := by
  let S := F.filter (EC1HubTypes.Special c W (i,0))
  let T := F.filter (EC1HubTypes.Special c W (i,1))
  have hcap (t : Fin 2) : (F.filter (EC1HubTypes.Special c W (i,t))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hunique (i,t) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hS : S.card ≤ 1 := hcap 0
  have hT : T.card ≤ 1 := hcap 1
  have hST : (S∪T).card=2 := by simpa only [star_eq_pair_union] using hcard
  have hsum := card_union_le S T
  have hSone : S.card=1 := by omega
  have hTone : T.card=1 := by omega
  have hdis : Disjoint S T := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h:=card_union_add_card_inter S T
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < T.card)
  refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,?_,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  intro hxy
  exact disjoint_left.mp hdis hx (hxy.symm ▸ hy)

theorem no_internal_edges_of_double_star {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (i : Fin 3) (hcard : (Star c W F i).card=2) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun i=>by have h:=hsize i; omega) hdis hjoin hno k x y (hFout x hx) (hFout y hy) hxT hyT
  obtain ⟨x,hx,y,hy,hxy,hxT,hyT⟩ := double_star_witnesses c W F huniq i hcard
  exact EC1Claim23.no_internal_edges_of_two_types c W m hm hsize hdis hjoin hno
    i x y hxy (hFout x hx) (hFout y hy) hxT hyT

theorem not_all_stars_double {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y) :
    ¬ ∀ i, (Star c W F i).card=2 := by
  intro hdouble
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by have h:=hsize 0; omega : 1 < (W 0).card)
  obtain ⟨i,hi⟩ := hcover u v huv
  exact no_internal_edges_of_double_star c W F m hm hsize hdis hjoin hno hFout
    i (hdouble i) 0 u hu v hv hi

theorem clique_of_other_stars_double {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (k : Fin 3) (hdouble : ∀ i, i ≠ k → (Star c W F i).card=2) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, u ≠ v → (c k).Adj u v := by
  intro j u hu v hv huv
  obtain ⟨i,hi⟩ := hcover u v huv
  by_cases hik : i=k
  · simpa only [hik] using hi
  · exact (no_internal_edges_of_double_star c W F m hm hsize hdis hjoin hno hFout
      i (hdouble i hik) j u hu v hv hi).elim

#print axioms double_star_witnesses
#print axioms not_all_stars_double
#print axioms clique_of_other_stars_double

end EC1SpecialSets
