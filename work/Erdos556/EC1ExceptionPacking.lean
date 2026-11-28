import EC1PackedCycle

/-!
Bilateral packing of exceptional vertices using ordered degree bounds.
New proof developed by @fqlx for Lemmas 16/17 in the EC1 argument for Erdős 556.
The two ordered neighbor selections use Mathlib's proved finite Hall theorem.
-/

open SimpleGraph Finset

namespace EC1PathUnits

/-- Pack exceptional vertices on both sides of a complete join.  The selected
core vertices have capacities `b+l+2*t` and `b+k`; a path of `2*t` edges on the
first side balances the two sizes.  Each exceptional vertex needs only its
ordered number of neighbors, with the second-side neighbors avoiding the path. -/
theorem cycle_of_bilateral_exception_degrees {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {b t k l : ℕ} (hb : 2≤b) (hk : k≤b) (hl : l+1≤b)
    (A B : Finset V) (hA : b+l+2*t≤A.card) (hB : b+k≤B.card)
    (x : Fin k ↪ V) (y : Fin l ↪ V) (P : Fin (2*t+1) ↪ V)
    (hAB : Disjoint A B) (hAx : ∀ i, x i∉A) (hAy : ∀ i, y i∉A)
    (hBx : ∀ i, x i∉B) (hBy : ∀ i, y i∉B) (hxy : ∀ i j, x i≠y j)
    (hPA : ∀ i, P i∈A)
    (hcross : ∀ a∈A, ∀ z∈B, G.Adj a z)
    (hpath : ∀ i : Fin (2*t), G.Adj (P i.castSucc) (P i.succ))
    (hxdeg : ∀ i, 2*(i.val+1)≤(B.filter (fun z => G.Adj (x i) z)).card)
    (hydeg : ∀ i, 2*(i.val+1)≤
      (A.filter (fun a => a∉Set.range P ∧ G.Adj (y i) a)).card) :
    cycleGraph (2*(b+k+l+t)) ⊑ G := by
  classical
  obtain ⟨nx,hnx⟩ := choose_ordered_neighbor_pairs
    (fun i => B.filter (fun z => G.Adj (x i) z)) hxdeg
  obtain ⟨ny,hny⟩ := choose_ordered_neighbor_pairs
    (fun i => A.filter (fun a => a∉Set.range P ∧ G.Adj (y i) a)) hydeg
  let nxB : Fin (2*k) ↪ B :=
    ⟨fun i => ⟨nx i,(mem_filter.mp (hnx i)).1⟩,
      fun i j he => nx.injective (congrArg Subtype.val he)⟩
  let nyA : Fin (2*l) ↪ A :=
    ⟨fun i => ⟨ny i,(mem_filter.mp (hny i)).1⟩,
      fun i j he => ny.injective (congrArg Subtype.val he)⟩
  let PA : Fin (2*t+1) ↪ A :=
    ⟨fun i => ⟨P i,hPA i⟩,fun i j he => P.injective (congrArg Subtype.val he)⟩
  have hPny (i : Fin (2*t+1)) (j : Fin (2*l)) : PA i≠nyA j := by
    intro he
    have he' : P i=ny j := congrArg Subtype.val he
    exact (mem_filter.mp (hny j)).2.1 ⟨i,he'⟩
  let S : (Fin (2*t+1) ⊕ Fin (2*l)) ↪ A :=
    ⟨Sum.elim PA nyA,PA.injective.sumElim nyA.injective hPny⟩
  let T : Fin (2*t+1+2*l) ↪ A := finSumFinEquiv.symm.toEmbedding.trans S
  have hinitA : 2*t+1+2*l≤b+l+2*t := by omega
  obtain ⟨pA,hpA⟩ := FourBlockPaths.extend_fin_embedding hinitA T (by simpa using hA)
  have hinitB : 2*k≤b+k := by omega
  obtain ⟨qB,hqB⟩ := FourBlockPaths.extend_fin_embedding hinitB nxB (by simpa using hB)
  let p : Fin (b+l+2*t) ↪ V :=
    ⟨fun i => (pA i).val,Subtype.val_injective.comp pA.injective⟩
  let q : Fin (b+k) ↪ V :=
    ⟨fun i => (qB i).val,Subtype.val_injective.comp qB.injective⟩
  have hp_mem (i) : p i∈A := (pA i).property
  have hq_mem (i) : q i∈B := (qB i).property
  have p_P (i : Fin (2*t+1)) :
      p ⟨i.val,by have := i.isLt; omega⟩=P i := by
    have he := hpA (Fin.castAdd (2*l) i)
    have hidx : Fin.castLE hinitA (Fin.castAdd (2*l) i)=
        (⟨i.val,by have := i.isLt; omega⟩ : Fin (b+l+2*t)) := Fin.ext rfl
    rw [hidx] at he
    have he' : pA ⟨i.val,by have := i.isLt; omega⟩ = PA i := by
      simpa [T,S] using he
    exact congrArg Subtype.val he'
  have p_ny (i : Fin (2*l)) :
      p ⟨2*t+1+i.val,by have := i.isLt; omega⟩=ny i := by
    have he := hpA (Fin.natAdd (2*t+1) i)
    have hidx : Fin.castLE hinitA (Fin.natAdd (2*t+1) i)=
        (⟨2*t+1+i.val,by have := i.isLt; omega⟩ : Fin (b+l+2*t)) := Fin.ext rfl
    rw [hidx] at he
    have he' : pA ⟨2*t+1+i.val,by have := i.isLt; omega⟩ = nyA i := by
      simpa [T,S] using he
    exact congrArg Subtype.val he'
  have q_nx (i : Fin (2*k)) :
      q ⟨i.val,by have := i.isLt; omega⟩=nx i := by
    exact congrArg Subtype.val (hqB i)
  apply cycle_of_bilateral_packed_slots G hb hk hl p q x y
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hp_mem i) (he.symm ▸ hq_mem j)
  · intro i j he
    exact hAx j (he ▸ hp_mem i)
  · intro i j he
    exact hAy j (he ▸ hp_mem i)
  · intro i j he
    exact hBx j (he ▸ hq_mem i)
  · intro i j he
    exact hBy j (he ▸ hq_mem i)
  · exact hxy
  · intro i j
    exact hcross _ (hp_mem i) _ (hq_mem j)
  · intro i j hij hj
    have hi : i.val<2*t+1 := by omega
    rw [p_P ⟨i.val,hi⟩,p_P ⟨j.val,by omega⟩]
    convert hpath ⟨i.val,by omega⟩ using 1
    congr 1
    congr 1
    exact Fin.ext hij
  · intro j i hi
    have hi' : i.val<2*k := by have := j.isLt; omega
    rw [q_nx ⟨i.val,hi'⟩]
    have he : (⟨i.val/2,by omega⟩ : Fin k)=j := by
      apply Fin.ext
      change i.val/2=j.val
      omega
    simpa only [he] using (mem_filter.mp (hnx ⟨i.val,hi'⟩)).2
  · intro j i hi
    have hi' : i.val-(2*t+1)<2*l := by have := j.isLt; omega
    have hival : 2*t+1+(i.val-(2*t+1))=i.val := by omega
    have he' := p_ny ⟨i.val-(2*t+1),hi'⟩
    have hidx : (⟨2*t+1+(i.val-(2*t+1)),by omega⟩ : Fin (b+l+2*t))=i :=
      Fin.ext hival
    rw [hidx] at he'
    rw [he']
    have he : (⟨(i.val-(2*t+1))/2,by omega⟩ : Fin l)=j := by
      apply Fin.ext
      change (i.val-(2*t+1))/2=j.val
      omega
    simpa only [he] using (mem_filter.mp (hny ⟨i.val-(2*t+1),hi'⟩)).2.2

end EC1PathUnits

#print axioms EC1PathUnits.cycle_of_bilateral_exception_degrees
