import BipartiteExactClassification

/-!
Output structures and normalization of the quantitative two-colour bipartite
classification. New proofs: @fqlx, following the quantitative complete-graph
stability argument recorded in finite_matching_stability_blueprint.md.
-/

open SimpleGraph Finset

namespace MatchingStability

def ExclusiveJoin {V : Type*} (R B : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y

theorem ExclusiveJoin.symm {V : Type*} {R B : SimpleGraph V} {X Y : Finset V}
    (h : ExclusiveJoin R B X Y) : ExclusiveJoin R B Y X := by
  intro y hy x hx
  exact ⟨(h x hx y hy).1.symm,fun hxy => (h x hx y hy).2 hxy.symm⟩

structure TwoColourRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r : ℕ) where
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X∪Y) (Z∪W)
  cardXY : X.card+Y.card=2*r
  cardZW : Z.card+W.card=2*r
  nonemptyX : X.Nonempty
  nonemptyY : Y.Nonempty
  nonemptyZ : Z.Nonempty
  nonemptyW : W.Nonempty
  redXZ : ExclusiveJoin R B X Z
  redYW : ExclusiveJoin R B Y W
  blueXW : ExclusiveJoin B R X W
  blueYZ : ExclusiveJoin B R Y Z

def TwoColourRectangle.transpose
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Z
  Y := p.W
  Z := p.X
  W := p.Y
  disjointXY := p.disjointZW
  disjointZW := p.disjointXY
  disjointSides := p.disjointSides.symm
  cardXY := p.cardZW
  cardZW := p.cardXY
  nonemptyX := p.nonemptyZ
  nonemptyY := p.nonemptyW
  nonemptyZ := p.nonemptyX
  nonemptyW := p.nonemptyY
  redXZ := p.redXZ.symm
  redYW := p.redYW.symm
  blueXW := p.blueYZ.symm
  blueYZ := p.blueXW.symm

def TwoColourRectangle.switch
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Y
  Y := p.X
  Z := p.W
  W := p.Z
  disjointXY := p.disjointXY.symm
  disjointZW := p.disjointZW.symm
  disjointSides := by simpa only [union_comm] using p.disjointSides
  cardXY := by rw [add_comm]; exact p.cardXY
  cardZW := by rw [add_comm]; exact p.cardZW
  nonemptyX := p.nonemptyY
  nonemptyY := p.nonemptyX
  nonemptyZ := p.nonemptyW
  nonemptyW := p.nonemptyZ
  redXZ := p.redYW
  redYW := p.redXZ
  blueXW := p.blueYZ
  blueYZ := p.blueXW

structure QuantitativeRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) extends TwoColourRectangle R B r where
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  orderedZW : Z.card ≤ W.card

structure QuantitativeStrip {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) where
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  lowerW : 2*(2*r+1-s) ≤ W.card
  redXW : ExclusiveJoin R B X W
  blueYW : ExclusiveJoin B R Y W

def QuantitativeStrip.swapColours
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (p : QuantitativeStrip B R r s) : QuantitativeStrip R B r s where
  X := p.Y
  Y := p.X
  W := p.W
  disjointXY := p.disjointXY.symm
  disjointXW := p.disjointYW
  disjointYW := p.disjointXW
  lowerX := p.lowerY
  upperX := p.upperY
  lowerY := p.lowerX
  upperY := p.upperX
  lowerW := p.lowerW
  redXW := p.blueYW
  blueYW := p.redXW

theorem TwoColourRectangle.quantitative
    {V : Type*} [Fintype V] [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (hs : 1 ≤ s) (p : TwoColourRectangle R B r)
    (hR : ¬ HasCM R s) (hB : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) := by
  have hxz : Disjoint p.X p.Z := p.disjointSides.mono subset_union_left subset_union_left
  have hxw : Disjoint p.X p.W := p.disjointSides.mono subset_union_left subset_union_right
  have hyz : Disjoint p.Y p.Z := p.disjointSides.mono subset_union_right subset_union_left
  have hyw : Disjoint p.Y p.W := p.disjointSides.mono subset_union_right subset_union_right
  have hsmall : ∃ q : TwoColourRectangle R B r, q.X.card ≤ s-1 ∧ q.Y.card ≤ s-1 := by
    by_cases hx : p.X.card ≤ s-1
    · by_cases hy : p.Y.card ≤ s-1
      · exact ⟨p,hx,hy⟩
      · have hybig : s ≤ p.Y.card := by omega
        have hz : p.Z.card ≤ s-1 := by
          by_contra! hn
          exact hB (HasCM.of_complete_join B p.Y p.Z s hyz hybig (by omega)
            (fun y hy z hz => (p.blueYZ y hy z hz).1))
        have hw : p.W.card ≤ s-1 := by
          by_contra! hn
          exact hR (HasCM.of_complete_join R p.Y p.W s hyw hybig (by omega)
            (fun y hy w hw => (p.redYW y hy w hw).1))
        exact ⟨p.transpose,hz,hw⟩
    · have hxbig : s ≤ p.X.card := by omega
      have hz : p.Z.card ≤ s-1 := by
        by_contra! hn
        exact hR (HasCM.of_complete_join R p.X p.Z s hxz hxbig (by omega)
          (fun x hx z hz => (p.redXZ x hx z hz).1))
      have hw : p.W.card ≤ s-1 := by
        by_contra! hn
        exact hB (HasCM.of_complete_join B p.X p.W s hxw hxbig (by omega)
          (fun x hx w hw => (p.blueXW x hx w hw).1))
      exact ⟨p.transpose,hz,hw⟩
  obtain ⟨q,hx,hy⟩ := hsmall
  have hsum := q.cardXY
  have hlx : 2*r+1-s ≤ q.X.card := by omega
  have hly : 2*r+1-s ≤ q.Y.card := by omega
  by_cases horder : q.Z.card ≤ q.W.card
  · exact ⟨{
      toTwoColourRectangle := q
      lowerX := hlx
      upperX := hx
      lowerY := hly
      upperY := hy
      orderedZW := horder }⟩
  · exact ⟨{
      toTwoColourRectangle := q.switch
      lowerX := hly
      upperX := hy
      lowerY := hlx
      upperY := hx
      orderedZW := le_of_not_ge horder }⟩

end MatchingStability

#print axioms MatchingStability.TwoColourRectangle.quantitative
