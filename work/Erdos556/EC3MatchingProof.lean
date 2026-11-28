import MatchingSplice
import FourBlockPathSupport
import Mathlib.Combinatorics.Hall.Finite

/-!
Matching-spliced dense bipartite cycle, the exact H2 proposed in PR14987.
The matching edges are kept as two-vertex segments. Hall's theorem assigns
the opposite part to the cyclic gaps between all segments.
Credit: @fqlx. The finite-embedding extension helper is from our separately
audited FourBlockPaths work; it depends only on Mathlib.
-/

open SimpleGraph Finset

namespace EC3Matching

theorem matching_spliced_cycle {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAB : Disjoint A B)
    (hb : B.card < m) (hb' : m ≤ B.card + m/20)
    (hsize : 2*m+10*d ≤ A.card+B.card)
    (hBA : ∀ z ∈ B, (A.filter (fun a => ¬ G.Adj z a)).card ≤ d)
    (hAb : ∀ a ∈ A, (B.filter (fun z => ¬ G.Adj a z)).card ≤ d)
    (hM : ∃ u v : Fin (2*(m-B.card)) → V,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let b := B.card
  let k := 2*(m-b)
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b,k]; omega
  have hbk : b+k ≤ A.card := by dsimp [b,k]; omega
  have hbd : 4*d ≤ b := by dsimp [b]; omega
  have htotal : 2*b+k=2*m := by dsimp [b,k]; omega
  obtain ⟨u,v,hu,hv,huv,hdisj⟩ := hM
  change Fin k → V at u v
  let f (i : Fin (2*k)) : A :=
    if h : i.val < k then ⟨u ⟨i.val,h⟩,(huv _).1⟩
    else ⟨v ⟨i.val-k,by have := i.isLt; omega⟩,(huv _).2.1⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    dsimp only [f] at he'
    split at he' <;> split at he'
    · exact Fin.ext (congrArg (fun z : Fin k => z.val) (hu he'))
    · exact (hdisj _ _ he').elim
    · exact (hdisj _ _ he'.symm).elim
    · have h := congrArg (fun z : Fin k => z.val) (hv he')
      change i.val-k=j.val-k at h
      exact Fin.ext (by omega)
  obtain ⟨p,hp⟩ := FourBlockPaths.extend_fin_embedding
    (show 2*k ≤ b+k by omega) (⟨f,hf⟩ : Fin (2*k) ↪ A)
    (by simpa using hbk)
  have p_u (i : Fin k) : (p ⟨i.val,by have := i.isLt; omega⟩).val = u i := by
    have h := congrArg Subtype.val (hp ⟨i.val,by have := i.isLt; omega⟩)
    simpa [f, i.isLt] using h
  have p_v (i : Fin k) : (p ⟨i.val+k,by have := i.isLt; omega⟩).val = v i := by
    have h := congrArg Subtype.val (hp ⟨i.val+k,by have := i.isLt; omega⟩)
    have hlt : ¬ i.val+k < k := by omega
    simpa [f, hlt] using h
  let xi (i : Fin b) : Fin (b+k) :=
    ⟨if i.val < k then i.val else i.val+k, by have := i.isLt; split <;> omega⟩
  let yi (i : Fin b) : Fin (b+k) := ⟨i.val+k, by have := i.isLt; omega⟩
  have hxi : Function.Injective xi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [xi] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  have hyi : Function.Injective yi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [yi] at h
    exact Fin.ext (by omega)
  let x : Fin b ↪ V := ⟨fun i => (p (xi i)).val, Subtype.val_injective.comp (p.injective.comp hxi)⟩
  let y : Fin b ↪ V := ⟨fun i => (p (yi i)).val, Subtype.val_injective.comp (p.injective.comp hyi)⟩
  have hxA (i) : x i ∈ A := (p (xi i)).property
  have hyA (i) : y i ∈ A := (p (yi i)).property
  have hxy : ∀ i j : Fin b, j.val < k → x i ≠ y j := by
    intro i j hj he
    have h := congrArg Fin.val (p.injective (Subtype.ext he))
    dsimp only [xi,yi] at h
    split at h <;> omega
  have same (i : Fin b) (hi : k ≤ i.val) : x i = y i := by
    dsimp only [x,y,Function.Embedding.coeFn_mk]
    congr 2
    apply Fin.ext
    simp only [xi,yi,if_neg (by omega : ¬i.val<k)]
  have hedge (i : Fin b) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have hu' : x i = u ⟨i.val,hi⟩ := by
      dsimp only [x,Function.Embedding.coeFn_mk,xi]
      simpa only [if_pos hi] using p_u ⟨i.val,hi⟩
    have hv' : y i = v ⟨i.val,hi⟩ := p_v ⟨i.val,hi⟩
    rw [hu',hv']
    exact (huv _).2.2
  let t (i : Fin b) : Finset V := B.filter
    (fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate b i)) z)
  have row (i : Fin b) : b ≤ (t i).card + 2*d := by
    let L := B.filter (fun z => ¬G.Adj (y i) z)
    let R := B.filter (fun z => ¬G.Adj (x (finRotate b i)) z)
    have sub : B ⊆ t i ∪ (L ∪ R) := by
      intro z hz
      by_cases h1 : G.Adj (y i) z
      · by_cases h2 : G.Adj (x (finRotate b i)) z
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,h1,h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h1⟩))
    have hL : L.card ≤ d := hAb _ (hyA i)
    have hR : R.card ≤ d := hAb _ (hxA _)
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := card_union_le L R
    dsimp [b]
    omega
  have column (z : V) (hz : z ∈ B) (w : Fin b ↪ V) (hw : ∀ i,w i ∈ A) :
      (univ.filter (fun i : Fin b => ¬G.Adj (w i) z)).card ≤ d := by
    apply (card_le_card_of_injOn w (t := A.filter (fun a => ¬G.Adj z a)) ?_ w.injective.injOn).trans (hBA z hz)
    intro i hi
    exact mem_filter.mpr ⟨hw i,fun h => (mem_filter.mp hi).2 h.symm⟩
  have hall : ∀ s : Finset (Fin b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have hti : (t i).card ≤ (s.biUnion t).card := card_le_card
        (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩)
      have hrow := row i
      omega
    · have hsub : B ⊆ s.biUnion t := by
        intro z hz
        by_contra hnot
        have h1 := column z hz y hyA
        let w : Fin b ↪ V := ⟨fun j => x (finRotate b j), x.injective.comp (finRotate b).injective⟩
        have h2 := column z hz w (fun j => hxA _)
        let L := univ.filter (fun j : Fin b => ¬G.Adj (y j) z)
        let R := univ.filter (fun j : Fin b => ¬G.Adj (x (finRotate b j)) z)
        have sub : s ⊆ L ∪ R := by
          intro j hj
          by_cases hL : G.Adj (y j) z
          · apply mem_union_right
            apply mem_filter.mpr
            refine ⟨mem_univ _,?_⟩
            intro hR
            exact hnot (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hz,hL,hR⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hL⟩)
        have hc := (card_le_card sub).trans (card_union_le ..)
        change L.card ≤ d at h1
        change R.card ≤ d at h2
        omega
      exact (show s.card ≤ b by simpa using card_le_univ s).trans (card_le_card hsub)
  obtain ⟨z,hz,hzt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let z' : Fin b ↪ V := ⟨z,hz⟩
  have hzB (i) : z' i ∈ B := (mem_filter.mp (hzt i)).1
  have hyz (i) : G.Adj (y i) (z' i) := (mem_filter.mp (hzt i)).2.1
  have hzx (i) : G.Adj (z' i) (x (finRotate b i)) := (mem_filter.mp (hzt i)).2.2.symm
  rw [←htotal]
  apply MatchingSplice.cycle_of_slots G hb2 hk x z' y
  · intro i j _ _ hij
    exact y.injective hij
  · exact hxy
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hxA i) (he ▸ hzB j)
  · intro i j _ he
    exact Finset.disjoint_left.mp hAB (hyA i) (he ▸ hzB j)
  · exact hedge
  · intro i hi
    rw [same i hi]
    exact hyz i
  · intro i _
    exact hyz i
  · exact hzx

end EC3Matching

#print axioms EC3Matching.matching_spliced_cycle
