import EC1InternalPaths
import EC1HubTypes

open Finset SimpleGraph

namespace EC1Claim23

theorem two_neighbors_avoiding {V : Type*} [DecidableEq V]
    (S T : Finset V) (u v : V) (hS : 4 ≤ S.card) (hT : 4 ≤ T.card) :
    ∃ a ∈ S, ∃ b ∈ T,
      a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b := by
  have hp : ({u,v} : Finset V).card ≤ 2 := by
    rcases card_pair_eq_one_or_two (a:=u) (b:=v) with h | h <;> omega
  obtain ⟨a,ha,haN⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : ({u,v} : Finset V).card < S.card)
  have ht : (insert a {u,v} : Finset V).card ≤ 3 := by
    have h := card_insert_le a ({u,v} : Finset V)
    omega
  obtain ⟨b,hb,hbN⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : (insert a {u,v} : Finset V).card < T.card)
  have ha' : a ≠ u ∧ a ≠ v := by simpa only [mem_insert,mem_singleton,not_or] using haN
  have hb' : b ≠ a ∧ b ≠ u ∧ b ≠ v := by simpa only [mem_insert,mem_singleton,not_or] using hbN
  exact ⟨a,ha,b,hb,ha'.1,ha'.2,hb'.2.1,hb'.2.2,hb'.1.symm⟩

theorem cycle_of_supported_paths {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S T : Finset V) {k l : ℕ}
    (p : Fin (k+1) ↪ V) (q : Fin (l+1) ↪ V) (x y : V)
    (hdis : Disjoint S T) (hpMem : ∀ i, p i ∈ S) (hqMem : ∀ i, q i ∈ T)
    (hx : x ∉ S ∪ T) (hy : y ∉ S ∪ T) (hxy : x ≠ y)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hxp : G.Adj x (p 0)) (hpy : G.Adj (p (Fin.last k)) y)
    (hyq : G.Adj y (q 0)) (hqx : G.Adj (q (Fin.last l)) x) :
    cycleGraph (k+l+4) ⊑ G := by
  apply EC1PathHubs.cycle_of_two_paths_and_hubs G p q x y
  · intro i j h
    exact Finset.disjoint_left.mp hdis (hpMem i) (h.symm ▸ hqMem j)
  · rintro ⟨i,hi⟩; exact hx (mem_union_left _ (hi ▸ hpMem i))
  · rintro ⟨i,hi⟩; exact hy (mem_union_left _ (hi ▸ hpMem i))
  · rintro ⟨i,hi⟩; exact hx (mem_union_right _ (hi ▸ hqMem i))
  · rintro ⟨i,hi⟩; exact hy (mem_union_right _ (hi ▸ hqMem i))
  · exact hxy
  · exact hp
  · exact hq
  · exact hxp
  · exact hpy
  · exact hyq
  · exact hqx

/-- Two different hub types, together with any edge inside the first core,
force the target even cycle. -/
theorem cycle_of_two_types_internal_first {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hA : m/2+8 ≤ A.card) (hB : m/2+8 ≤ B.card)
    (hC : m/2+8 ≤ C.card) (hD : m/2+8 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A∪B) (C∪D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hxy : x ≠ y)
    (hx : x ∉ (A∪B)∪(C∪D)) (hy : y ∉ (A∪B)∪(C∪D))
    (hxT : EC1HubTypes.HubType G A B C D x)
    (hyT : EC1HubTypes.HubType G A B D C y)
    (u v : V) (hu : u ∈ A) (hv : v ∈ A) (huv : G.Adj u v) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let r := (m-4)/2
  let s := m-4-r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s,r]; omega
  have hrle : r ≤ m/2 := by dsimp [r]; omega
  have hsle : s ≤ m/2 := by dsimp [s,r]; omega
  have hrs : r+s+4=m := by dsimp [s,r]; omega
  have hDC : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c :=
    fun d hd c hc => (hCD c hc d hd).symm
  have hnormal (E F : Finset V) (hE : m/2+8 ≤ E.card)
      (hF : m/2+8 ≤ F.card) (hef : Disjoint E F)
      (hjoin : ∀ a ∈ E, ∀ b ∈ F, G.Adj a b)
      (a b : V) (ha : a ∈ E) (hb : b ∈ F) :
      ∃ p : Fin (2*s+2) ↪ V,
        p 0=a ∧ p (Fin.last (2*s+1))=b ∧
        (∀ i : Fin (2*s+1), G.Adj (p i.castSucc) (p i.succ)) ∧
        (∀ i, p i ∈ E∪F) := by
    have hbdeg : 2 ≤ (E.filter (G.Adj b)).card := by
      rw [filter_eq_self.mpr (fun z hz => (hjoin z hz b hb).symm)]
      omega
    exact EC1DensePaths.odd_path G E F (d:=0) hs (by omega) (by omega) hef
      (EC1SpecialVertices.holes_zero_of_complete G E F hjoin) ha hb hbdeg
  rcases hxT with ⟨hxA,hxC⟩ | ⟨hxB,hxD⟩
  · rcases hyT with ⟨hyA,hyD⟩ | ⟨hyB,hyC⟩
    · obtain ⟨a,ha,b,hb,hau,hav,hbu,hbv,hab⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj x)) (A.filter (G.Adj y)) u v hxA hyA
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (D.filter (G.Adj y)) (C.filter (G.Adj x)) u v hyD hxC
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.same_left G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav hbu hbv hab
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := hnormal D C hD hC hCDdis.symm hDC c d
        (mem_filter.mp hc).1 (mem_filter.mp hd).1
      have hqm' i : q i ∈ C∪D := by simpa only [union_comm D C] using hqm i
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm'
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
    · obtain ⟨a,ha,b,hb,hau,hav,_,_,_⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj x)) (B.filter (G.Adj y)) u v hxA hyB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (C.filter (G.Adj y)) (C.filter (G.Adj x)) u v hyC hxC
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.opposite G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := EC1DensePaths.even_path G C D (d:=0) hs
        (by omega) (by omega) hCDdis (EC1SpecialVertices.holes_zero_of_complete G C D hCD)
        (mem_filter.mp hc).1 (mem_filter.mp hd).1 hcd
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
  · rcases hyT with ⟨hyA,hyD⟩ | ⟨hyB,hyC⟩
    · obtain ⟨a,ha,b,hb,hau,hav,_,_,_⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj y)) (B.filter (G.Adj x)) u v hyA hxB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (D.filter (G.Adj y)) (D.filter (G.Adj x)) u v hyD hxD
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.opposite G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav
      obtain ⟨p',hp'0,hp'1,hp',hp'm⟩ := EC1InternalPaths.reverse_path G p hp
      have hp'm' i : p' i ∈ A∪B := by obtain ⟨j,hj⟩ := hp'm i; rw [hj]; exact hpm j
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := EC1DensePaths.even_path G D C (d:=0) hs
        (by omega) (by omega) hCDdis.symm (EC1SpecialVertices.holes_zero_of_complete G D C hDC)
        (mem_filter.mp hc).1 (mem_filter.mp hd).1 hcd
      have hqm' i : q i ∈ C∪D := by simpa only [union_comm D C] using hqm i
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p' q x y hdis hp'm' hqm'
        hx hy hxy hp' hq
        (by rw [hp'0,hp1]; exact (mem_filter.mp hb).2)
        (by rw [hp'1,hp0]; exact (mem_filter.mp ha).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
    · obtain ⟨a,ha,b,hb,_,_,_,_,hab⟩ :=
        two_neighbors_avoiding (B.filter (G.Adj x)) (B.filter (G.Adj y)) u v hxB hyB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (C.filter (G.Adj y)) (D.filter (G.Adj x)) u v hyC hxD
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.same_right G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hab
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := hnormal C D hC hD hCDdis hCD c d
        (mem_filter.mp hc).1 (mem_filter.mp hd).1
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega

theorem cycle_of_two_types_internal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hA : m/2+8 ≤ A.card) (hB : m/2+8 ≤ B.card)
    (hC : m/2+8 ≤ C.card) (hD : m/2+8 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A∪B) (C∪D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hxy : x ≠ y)
    (hx : x ∉ (A∪B)∪(C∪D)) (hy : y ∉ (A∪B)∪(C∪D))
    (hxT : EC1HubTypes.HubType G A B C D x)
    (hyT : EC1HubTypes.HubType G A B D C y)
    (u v : V)
    (hcore : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨
      (u ∈ C ∧ v ∈ C) ∨ (u ∈ D ∧ v ∈ D))
    (huv : G.Adj u v) : cycleGraph (2*m) ⊑ G := by
  rcases hcore with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact cycle_of_two_types_internal_first G A B C D m hm hA hB hC hD
      hABdis hCDdis hdis hAB hCD x y hxy hx hy hxT hyT u v hu hv huv
  · apply cycle_of_two_types_internal_first G B A D C m hm hB hA hD hC
      hABdis.symm hCDdis.symm
      (by simpa only [union_comm B A,union_comm D C] using hdis)
      (fun b hb a ha => (hAB a ha b hb).symm)
      (fun d hd c hc => (hCD c hc d hd).symm) x y hxy
      (by simpa only [union_comm B A,union_comm D C] using hx)
      (by simpa only [union_comm B A,union_comm D C] using hy)
      (by simpa only [EC1HubTypes.HubType,or_comm] using hxT)
      (by simpa only [EC1HubTypes.HubType,or_comm] using hyT) u v hu hv huv
  · apply cycle_of_two_types_internal_first G C D A B m hm hC hD hA hB
      hCDdis hABdis hdis.symm hCD hAB x y hxy
      (by simpa only [union_comm (C∪D) (A∪B)] using hx)
      (by simpa only [union_comm (C∪D) (A∪B)] using hy)
      (by dsimp [EC1HubTypes.HubType] at *; tauto)
      (by dsimp [EC1HubTypes.HubType] at *; tauto) u v hu hv huv
  · apply cycle_of_two_types_internal_first G D C B A m hm hD hC hB hA
      hCDdis.symm hABdis.symm
      (by simpa only [union_comm B A,union_comm D C] using hdis.symm)
      (fun d hd c hc => (hCD c hc d hd).symm)
      (fun b hb a ha => (hAB a ha b hb).symm) x y hxy
      (by simpa only [union_comm B A,union_comm D C,union_comm (C∪D) (A∪B)] using hx)
      (by simpa only [union_comm B A,union_comm D C,union_comm (C∪D) (A∪B)] using hy)
      (by dsimp [EC1HubTypes.HubType] at *; tauto)
      (by dsimp [EC1HubTypes.HubType] at *; tauto) u v hu hv huv

theorem no_internal_edges_of_two_types {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (i : Fin 3) (x y : V) (hxy : x ≠ y)
    (hx : ∀ j, x ∉ W j) (hy : ∀ j, y ∉ W j)
    (hxT : EC1HubTypes.Special c W (i,0) x)
    (hyT : EC1HubTypes.Special c W (i,1) y) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  intro j u hu v hv huv
  let p := EC1HubTypes.typeBlocks (i,0)
  have hinj : Function.Injective p := EC1HubTypes.typeBlocks_injective (i,0)
  have hd (a b : Fin 4) (hab : a ≠ b) : Disjoint (W (p a)) (W (p b)) :=
    hdis _ _ (fun h => hab (hinj h))
  have hdu : Disjoint (W (p 0)∪W (p 1)) (W (p 2)∪W (p 3)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hd 0 2 (by decide),hd 0 3 (by decide)⟩,
      ⟨hd 1 2 (by decide),hd 1 3 (by decide)⟩⟩
  have h01 : ∀ x ∈ W (p 0), ∀ y ∈ W (p 1), (c i).Adj x y := by
    intro x hx y hy
    simpa only [p,(EC1HubTypes.typeBlocks_colour (i,0)).1] using
      hjoin _ _ (fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)) x hx y hy
  have h23 : ∀ x ∈ W (p 2), ∀ y ∈ W (p 3), (c i).Adj x y := by
    intro x hx y hy
    simpa only [p,(EC1HubTypes.typeBlocks_colour (i,0)).2] using
      hjoin _ _ (fun h => (by decide : (2 : Fin 4) ≠ 3) (hinj h)) x hx y hy
  have hxT' : EC1HubTypes.HubType (c i) (W (p 0)) (W (p 1)) (W (p 2)) (W (p 3)) x := hxT
  have hyT' : EC1HubTypes.HubType (c i) (W (p 0)) (W (p 1)) (W (p 3)) (W (p 2)) y := by
    fin_cases i <;> exact hyT
  have hcore : (u ∈ W (p 0) ∧ v ∈ W (p 0)) ∨ (u ∈ W (p 1) ∧ v ∈ W (p 1)) ∨
      (u ∈ W (p 2) ∧ v ∈ W (p 2)) ∨ (u ∈ W (p 3) ∧ v ∈ W (p 3)) := by
    obtain ⟨a,ha⟩ := (Finite.surjective_of_injective hinj) j
    have hu' : u ∈ W (p a) := by rw [ha]; exact hu
    have hv' : v ∈ W (p a) := by rw [ha]; exact hv
    fin_cases a <;> tauto
  apply hno i
  exact cycle_of_two_types_internal (c i) _ _ _ _ m hm
    (hsize _) (hsize _) (hsize _) (hsize _) (hd 0 1 (by decide)) (hd 2 3 (by decide))
    hdu h01 h23 x y hxy
    (by simp only [mem_union,not_or]; exact ⟨⟨hx _,hx _⟩,hx _,hx _⟩)
    (by simp only [mem_union,not_or]; exact ⟨⟨hy _,hy _⟩,hy _,hy _⟩)
    hxT' hyT' u v hcore huv

#print axioms cycle_of_two_types_internal_first
#print axioms no_internal_edges_of_two_types

end EC1Claim23
