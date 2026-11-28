import EC1PathPacking
import EC1CorePaths
import EC1RegularPartition

open Finset SimpleGraph EC1Pattern

namespace EC1PositiveCase

theorem sum_at_partners (a : Fin 4) (s : Fin 4 → ℕ) :
    s a+s (partner 0 a)+s (partner 1 a)+s (partner 2 a) = ∑ j, s j := by
  fin_cases a <;> simp [partner,Fin.sum_univ_four] <;> omega

/-- The EC1 main case in which exactly one enlarged block reaches `m`.
An Erdős--Gallai path handles its partner deficit; if it is too long for the
available excess, a three-color pigeonhole assigns enough special vertices
to one of the three partner blocks. -/
theorem cycle_of_large_part {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFT : ∀ i, Disjoint F (T i))
    (hF : F.card ≤ 6)
    (hcount : (∑ j, (T j).card)+F.card = 4*m)
    (hcore : ∀ j, m ≤ (W j).card+e)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (pairColour i j)).Adj v w)).card ≤ 12)
    (a : Fin 4) (ha : m ≤ (T a).card)
    (hsmall : ∀ i : Fin 3, (T (partner i a)).card < m) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  let d : Fin 3 → ℕ := fun i => m-(T (partner i a)).card
  let excess := (T a).card-m
  have hdpos : ∀ i, 1 ≤ d i := by intro i; have h:=hsmall i; dsimp [d]; omega
  have hdle : ∀ i, d i ≤ e := by
    intro i
    have hc := hcore (partner i a)
    have hs := card_le_card (hWT (partner i a))
    dsimp [d]; omega
  have hdadd : ∀ i, (T (partner i a)).card+d i=m := by
    intro i
    have hs:=hsmall i
    dsimp [d]; omega
  have hexcess : (T a).card=m+excess := by dsimp [excess]; omega
  have hbalance : d 0+d 1+d 2=excess+F.card := by
    have hs := sum_at_partners a (fun j => (T j).card)
    have h0:=hdadd 0
    have h1:=hdadd 1
    have h2:=hdadd 2
    omega
  have hpathsize : 2*(d 0+d 1+d 2) ≤ (W a).card := by
    have hc:=hcore a
    have h0:=hdle 0
    have h1:=hdle 1
    have h2:=hdle 2
    omega
  obtain ⟨i,P,hPA,hP⟩ := EC1CorePaths.prescribed_path c (W a) d hdpos hpathsize
    (fun x _ y _ hxy => hcover x y hxy)
  have hpack (j : Fin 3) (t : ℕ) (ht : t ≤ 2*e)
      (Q : Fin (2*t+1) ↪ V) (hQA : ∀ k, Q k ∈ W a)
      (hQ : ∀ k : Fin (2*t), (c j).Adj (Q k.castSucc) (Q k.succ))
      (S : Finset V) (hSF : S ⊆ F)
      (hX : m+t ≤ (T a).card) (hY : m-t ≤ (T (partner j a)).card+S.card)
      (hdeg : ∀ v ∈ S, 10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card) :
      cycleGraph (2*m) ⊑ c j := by
    apply EC1GraphPacking.cycle_of_path_parts_of_strong_degrees (P := Q) (c j)
      (T a) (T (partner j a)) (W a) (W (partner j a)) ∅ S hm ht
      (hWT a) (hWT (partner j a)) (hTdis a (partner j a) (partner_ne j a).symm)
      (by simp) (disjoint_union_right.mpr
        ⟨(hFT a).mono_left hSF,(hFT (partner j a)).mono_left hSF⟩)
      (by simp) (hextras a) (hextras (partner j a)) (by simp)
      ((card_le_card hSF).trans hF)
      (by simpa using hX) hY
    · simpa only [partner_colour] using hjoin a (partner j a) (partner_ne j a).symm
    · intro x hx
      simpa only [partner_colour] using hholes a x hx (partner j a) (partner_ne j a)
    · intro y hy
      have hc : pairColour (partner j a) a=j := by rw [pairColour_symm,partner_colour]
      simpa only [hc] using hholes (partner j a) y hy a (partner_ne j a).symm
    · exact hQA
    · exact hQ
    · simp
    · exact hdeg
  by_cases hfit : d i ≤ excess
  · refine ⟨i,hpack i (d i) (by have h:=hdle i; omega) P hPA hP ∅ (empty_subset F) ?_ ?_ ?_⟩
    · omega
    · have h:=hdadd i; simp only [card_empty,add_zero]; omega
    · simp
  · have hlarge : excess < d i := by omega
    have hmajor (v : V) (hv : v ∈ F) :
        ∃ j : Fin 3, 10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      have hvout : v ∉ W a := fun h => Finset.disjoint_left.mp (hFT a) hv (hWT a h)
      have hs := EC1RegularPartition.colour_degree_sum c hcover hunique (W a) v hvout
      have hc:=hcore a
      by_contra! hn
      have h0:=hn 0
      have h1:=hn 1
      have h2:=hn 2
      omega
    have hmajor' (v : V) : ∃ j : Fin 3, v ∈ F →
        10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      by_cases hv : v ∈ F
      · obtain ⟨j,hj⟩ := hmajor v hv
        exact ⟨j,fun _=>hj⟩
      · exact ⟨0,fun h=>(hv h).elim⟩
    choose colour hcolour using hmajor'
    let S : Fin 3 → Finset V := fun j => F.filter (fun v=>colour v=j)
    have hSF : ∀ j, S j ⊆ F := fun _ => filter_subset _ _
    have hSdeg : ∀ j, ∀ v ∈ S j,
        10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      intro j v hv
      obtain ⟨hvF,hvj⟩ := mem_filter.mp hv
      simpa only [hvj] using hcolour v hvF
    have hScount : (S 0).card+(S 1).card+(S 2).card=F.card := by
      have h := sum_card_fiberwise_eq_card_filter F (univ : Finset (Fin 3)) colour
      simpa [S,Fin.sum_univ_three,add_assoc] using h
    let q : Fin 3 → ℕ := fun j => if j=i then d j-excess else d j
    have hqsum : q 0+q 1+q 2=F.card := by
      fin_cases i <;> simp [q] at hlarge ⊢ <;> omega
    have hexists : ∃ j, q j ≤ (S j).card := by
      by_contra! hn
      have h0:=hn 0
      have h1:=hn 1
      have h2:=hn 2
      omega
    obtain ⟨j,hj⟩ := hexists
    by_cases hji : j=i
    · subst j
      have hQi : excess ≤ d i := by omega
      obtain ⟨Q,hQ,hQr⟩ := EC1CorePaths.initial_segment (c i)
        (Nat.mul_le_mul_left 2 hQi) P hP
      have hQA : ∀ k, Q k ∈ W a := by
        intro k
        obtain ⟨l,hl⟩:=hQr k
        rw [hl]
        exact hPA l
      refine ⟨i,hpack i excess (by have h:=hdle i; omega) Q hQA hQ (S i) (hSF i)
        (by omega) ?_ (hSdeg i)⟩
      have hd:=hdadd i
      have hj' : d i-excess ≤ (S i).card := by simpa [q] using hj
      omega
    · obtain ⟨Q,_hQ,hQr⟩ := EC1CorePaths.initial_segment (c i) (Nat.zero_le (2*d i)) P hP
      have hQA : ∀ k, Q k ∈ W a := by
        intro k
        obtain ⟨l,hl⟩:=hQr k
        rw [hl]
        exact hPA l
      refine ⟨j,hpack j 0 (by omega) Q hQA (fun k=>Fin.elim0 k) (S j) (hSF j)
        (by simpa using ha) ?_ (hSdeg j)⟩
      have hd:=hdadd j
      have hj' : d j ≤ (S j).card := by simpa [q,hji] using hj
      omega

#print axioms cycle_of_large_part

end EC1PositiveCase
