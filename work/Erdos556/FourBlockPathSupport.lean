import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/- Reused verbatim from LeftToSolve note55332 by @abduljaleel,
2026-11-27T22:27:57Z, for Erdos556 large even cycle problem. -/

open SimpleGraph

theorem cycle_of_internal_path_and_complete_join {V : Type*} (G : SimpleGraph V)
    {m s : ℕ} (hm : 2 ≤ m) (hs : s < m)
    (p : Fin (m+s) ↪ V) (q : Fin (m-s) ↪ V)
    (hdisj : ∀ i j, p i ≠ q j) (hcross : ∀ i j, G.Adj (p i) (q j))
    (hpath : ∀ i j : Fin (m+s), j.val = i.val + 1 → j.val ≤ 2*s → G.Adj (p i) (p j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let inA (i : Fin (2*m)) : Prop := i.val < 2*s ∨ i.val % 2 = 0
  let ai (i : Fin (2*m)) : Fin (m+s) :=
    ⟨if i.val < 2*s then i.val else s+i.val/2, by
      have := i.isLt
      split <;> omega⟩
  let bi (i : Fin (2*m)) : Fin (m-s) := ⟨i.val/2-s, by have := i.isLt; omega⟩
  let f (i : Fin (2*m)) : V := if inA i then p (ai i) else q (bi i)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : inA a <;> by_cases hb : inA b
    · have he := congrArg Fin.val (p.injective
        (by simpa only [f, if_pos ha, if_pos hb] using hab : p (ai a) = p (ai b)))
      dsimp only [ai] at he
      dsimp only [inA] at ha hb
      apply Fin.ext
      split at he <;> split at he <;> omega
    · exact (hdisj _ _ (by simpa only [f, if_pos ha, if_neg hb] using hab)).elim
    · exact (hdisj _ _ (by simpa only [f, if_neg ha, if_pos hb] using hab.symm)).elim
    · have he := congrArg Fin.val (q.injective
        (by simpa only [f, if_neg ha, if_neg hb] using hab : q (bi a) = q (bi b)))
      dsimp only [inA] at ha hb
      dsimp only [bi] at he
      exact Fin.ext (by omega)
  have step (a b : Fin (2*m)) (hz : (b-a).val = 1) : G.Adj (f a) (f b) := by
    have hsize := a.isLt
    have hbsize := b.isLt
    rw [Fin.val_sub] at hz
    have hab : b.val = a.val+1 ∨ (a.val+1 = 2*m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2*m-a.val+b.val = 2*m+(b.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inr (by omega)
    by_cases ha : inA a <;> by_cases hb : inA b
    · simp only [f, if_pos ha, if_pos hb]
      dsimp only [inA] at ha hb
      apply hpath <;> dsimp only [ai]
      · split <;> split <;> omega
      · split <;> omega
    · simpa only [f, if_pos ha, if_neg hb] using hcross (ai a) (bi b)
    · simpa only [f, if_neg ha, if_pos hb] using (hcross (ai b) (bi a)).symm
    · dsimp only [inA] at ha hb
      omega
  let hom : cycleGraph (2*m) →g G := ⟨f, by
    intro a b hab
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, hinj⟩⟩

namespace FourBlockPaths

open SimpleGraph

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (hkl : k ≤ l) (f : Fin k ↪ A) (hsize : l ≤ Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE hkl i) = f i := by
  classical
  revert hsize
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hsize
    obtain ⟨g, hg⟩ := ih (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have hb := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at hb
      omega
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g hx, ?_⟩
    intro i
    change Fin.Embedding.snoc g hx (Fin.castLE hkn i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]

/-- A path of at least `2*s` edges in `A` combines with a complete join to `B`.
The first `2*s+1` path vertices are retained and the embedding is filled by unused vertices of `A`.
The final splice is the lemma from @abduljaleel's note55332. -/
theorem cycle_of_path_and_complete_join {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) {m s : ℕ}
    (hm : 2 ≤ m) (hs : s < m) (hA : m + s ≤ A.card) (hB : m - s ≤ B.card)
    (hdisj : Disjoint A B) (hcross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {u v : A} (p : (G.induce (A : Set V)).Walk u v)
    (hp : p.IsPath) (hlen : 2 * s ≤ p.length) : cycleGraph (2 * m) ⊑ G := by
  classical
  let path : Fin (2 * s + 1) ↪ A :=
    ⟨fun i => p.getVert i.val, fun i j hij => Fin.ext
      (hp.getVert_injOn (by show i.val ≤ p.length; have := i.isLt; omega)
        (by show j.val ≤ p.length; have := j.isLt; omega) hij)⟩
  have hinit : 2 * s + 1 ≤ m + s := by omega
  obtain ⟨g, hg⟩ := extend_fin_embedding hinit path (by simpa using hA)
  obtain ⟨h⟩ : Nonempty (Fin (m - s) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hB)
  let p' : Fin (m + s) ↪ V := ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective⟩
  let q' : Fin (m - s) ↪ V := ⟨fun i => (h i).val, Subtype.val_injective.comp h.injective⟩
  have initial (i : Fin (m + s)) (hi : i.val ≤ 2 * s) :
      p' i = (p.getVert i.val).val := by
    have he := congrArg Subtype.val (hg ⟨i.val, by omega⟩)
    exact he
  refine cycle_of_internal_path_and_complete_join G hm hs p' q' ?_ ?_ ?_
  · intro i j he
    apply Finset.disjoint_left.mp hdisj (g i).property
    change p' i ∈ B
    rw [he]
    exact (h j).property
  · intro i j
    exact hcross _ (g i).property _ (h j).property
  · intro i j hij hj
    rw [initial i (by omega), initial j hj, hij]
    exact p.adj_getVert_succ (by omega)

end FourBlockPaths

#print axioms FourBlockPaths.extend_fin_embedding
#print axioms FourBlockPaths.cycle_of_path_and_complete_join
