import EC1HubTypes

open Finset SimpleGraph

namespace EC1HubTypes

/-- A vertex is special in a given colour precisely when it links two cores
which belong to different prescribed components of that colour. -/
theorem exists_special_iff
    {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (v : V) :
    (∃ t : Fin 2, Special c W (i,t) v) ↔
    ∃ a b : Fin 4, a ≠ b ∧ EC1Pattern.pairColour a b ≠ i ∧
      4 ≤ ((W a).filter ((c i).Adj v)).card ∧
      4 ≤ ((W b).filter ((c i).Adj v)).card := by
  fin_cases i <;>
    simp [Fin.exists_fin_succ, Special, HubType, typeBlocks, EC1Pattern.pairColour] <;>
    tauto

/-- Relabeling colours and the four-block pattern transports the union of
the two special types of each colour. -/
theorem exists_special_relabel
    {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V)
    (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4))
    (hp : ∀ a b : Fin 4, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b))
    (i : Fin 3) (v : V) :
    (∃ t : Fin 2, Special (fun k => c (σ k)) (fun b => W (π b)) (i,t) v) ↔
    (∃ t : Fin 2, Special c W (σ i,t) v) := by
  rw [exists_special_iff, exists_special_iff]
  constructor
  · rintro ⟨a,b,hab,hcol,ha,hb⟩
    refine ⟨π a,π b,π.injective.ne hab,?_,ha,hb⟩
    rw [hp a b hab]
    exact σ.injective.ne hcol
  · rintro ⟨a,b,hab,hcol,ha,hb⟩
    have hab' : π.symm a ≠ π.symm b := π.symm.injective.ne hab
    refine ⟨π.symm a,π.symm b,hab',?_,?_,?_⟩
    · intro hc
      have h := hp (π.symm a) (π.symm b) hab'
      simp only [π.apply_symm_apply,hc] at h
      exact hcol h
    · simpa only [π.apply_symm_apply] using ha
    · simpa only [π.apply_symm_apply] using hb

/-- The complete exceptional set is invariant under pattern-preserving
colour and block relabeling. -/
theorem special_set_relabel
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V)
    (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4))
    (hp : ∀ a b : Fin 4, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b)) :
    univ.filter (fun v => (∀ i, v ∉ W (π i)) ∧
      ∃ k, Special (fun i => c (σ i)) (fun b => W (π b)) k v) =
    univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v) := by
  classical
  ext v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hout,⟨i,t⟩,ht⟩
    refine ⟨?_,?_⟩
    · intro j
      simpa only [π.apply_symm_apply] using hout (π.symm j)
    · obtain ⟨u,hu⟩ := (exists_special_relabel c W σ π hp i v).mp ⟨t,ht⟩
      exact ⟨(σ i,u),hu⟩
  · rintro ⟨hout,⟨i,t⟩,ht⟩
    refine ⟨fun j => hout (π j),?_⟩
    have h : ∃ u : Fin 2, Special c W (σ (σ.symm i),u) v := by
      simpa only [σ.apply_symm_apply] using (show ∃ u : Fin 2, Special c W (i,u) v from ⟨t,ht⟩)
    obtain ⟨u,hu⟩ := (exists_special_relabel c W σ π hp (σ.symm i) v).mpr h
    exact ⟨(σ.symm i,u),hu⟩

end EC1HubTypes

#print axioms EC1HubTypes.exists_special_iff
#print axioms EC1HubTypes.exists_special_relabel
#print axioms EC1HubTypes.special_set_relabel
