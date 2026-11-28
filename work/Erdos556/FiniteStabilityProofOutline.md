# Checked finite stability and exclusive-density transfer

This note records the finite and density-transfer pieces now checked by Lean.
It does not by itself assert that the full eventual cycle Ramsey theorem has
passed its final reference checker. The remaining whole-theorem work combines
these pieces with regularity, the long-cycle embedding, and the three checked
absorption cases.

Primary mathematical source: Shoham Letzter, *An improvement on Łuczak's
connected matchings method*, especially Lemma 5.1 and the completion method:
https://discovery.ucl.ac.uk/id/eprint/10148495/2/Letzter_matchings.pdf .
The explicit finite cleaning bounds and quantitative conversion below are
formalized here with credit to @fqlx.

## 1. Exact checked finite endpoint

`MatchingStability.quantitative_finite_stability` in
`FiniteExtremalStability.lean` is proved for three symmetric loopless graphs
`c : Fin 3 → SimpleGraph V` whose union covers the complete graph on `4m`
vertices. An edge may carry more than one color. The conclusion is:

- some color has a connected matching of at least `m+h` edges; or
- there is an EC1 partition; or
- there is an EC2 partition; or
- there is an EC3 partition with stronger size margins than the absorption
  theorem needs.

Every extremal conclusion includes a color permutation. Prescribed pairs
have a bound on the number of ordered pairs which are not **exclusive** in
the prescribed color. Here exclusive means adjacent in that color and not
adjacent in either other color. This is essential for transfer from a
completed reduced multicoloring back to the original graph.

The parameters are the checked structure
`RegimeParameters m h α μ δ`:

- `h ≥ 1`, `m ≥ 1000h`;
- `0 < α ≤ 1/100`;
- `0 < μ ≤ α/1000`;
- `δ > 0`;
- `h ≤ αm/100000`;
- `h ≤ μm/10000`;
- `h ≤ δμ²m/100000`.

The eventual application fixes α and μ before δ, then makes `h/m` small
enough after δ is supplied. The parameters therefore have the required
quantifier order.

The endpoint and its no-connected-matching variant both pass with exactly
`[propext, Classical.choice, Quot.sound]`.

## 2. The complete-graph classification feeding the endpoint

The separately checked theorem
`quantitative_complete_three_color_classification` gives one of two exclusive
cores when there is no connected `(m+h)`-matching.

Put `r=m−4h`, `L=m−9h+1`, and `U=m+h−1`.

### Four-class core

There are pairwise-disjoint X,Y,Z,W with:

- `|X|+|Y|=|Z|+|W|=2r`;
- `L≤|X|,|Y|≤U`;
- `10h−1≤|Z|≤|W|`;
- X-Z and Y-W exclusively red;
- X-W and Y-Z exclusively blue;
- X-Y and Z-W exclusively green.

Exactly `16h` vertices are outside these four blocks.

### Clique core

There are pairwise-disjoint X,Y,W with:

- `L≤|X|,|Y|≤U`;
- `|W|≥2m−58h+10`;
- X-W exclusively red and Y-W exclusively blue;
- W an exclusive green clique.

The records are `QuantitativeFourBlockCore` and `QuantitativeCliqueCore`,
defined in `QuantitativeThreeColourCore.lean`. The complete classification
comes from independent essential-vertex deletions in the three colors,
the exact finite connected-matching induction, the two-color bipartite
classification, and the following two cleaning arguments.

## 3. Two finite matching arguments used in the classification

### Internal matching plus a complete join

Let X and W be disjoint, X nonempty, and let all X-W edges be red. Suppose
`|X|≤s` and `2s≤|W|+|X|`. An internal red matching of `s−|X|` edges in W
can be extended to a connected red s-matching:

1. trim the internal matching to exactly `s−|X|` edges;
2. it uses `2(s−|X|)` vertices of W;
3. the capacity inequality leaves at least `|X|` unused vertices in W;
4. match all X into those unused vertices;
5. all matching vertices lie in one red component through X.

This is `HasCM.of_internal_matching_and_join`.

If no red s-matching exists, endpoints of a maximal internal red matching
cover all red edges in W and have cardinality at most
`2(s−|X|−1)`. The maximum is even, which supplies the sharp minus-one term.
Doing this independently for red and blue deletes at most

`2(s−|X|−1)+2(s−|Y|−1)`

vertices. The remaining W' has no red or blue edges. Complete three-color
coverage therefore makes W' an exclusive green clique. The general theorem
is `strip_clique_cleanup_exclusive`; its numerical version gives
`|W'|≥2m−58h+10` when `s=m+h`, both partner blocks lie in `[L,U]`, and
`|W|≥2L`.

### Forcing the remaining rectangle joins

Suppose the four red/blue cross joins are complete. A red edge connecting
X∪Z to Y∪W joins two disjoint matchings of sizes

`min(|X|,|Z|)` and `min(|Y|,|W|)`.

If their sum is at least s, the edge produces a connected red s-matching.
The analogous blue statement uses X∪W and Y∪Z. Thus, when both minimum-sum
inequalities hold, every X-Y and Z-W edge is exclusively green.

For the quantitative rectangle these inequalities follow from
`|X|,|Y|≥L`, `|Z|≥10h−1`, `|Z|≤|W|`, and `|Z|+|W|=2r`.
`RectangleThirdColour.lean` checks both the general and numerical versions.

## 4. Conversion into the three extremal patterns

Let `τ=α/100`.

| Regime | Core block order in the absorption convention | Color order |
|---|---|---|
| EC1 | X,Z,Y,W | red, blue, green |
| EC2 | first half of W', second half of W', X,Y | green, red, blue |
| EC3 | W,X,Y,Z | blue, green, red |

The color orders in this table are permutations of the classification's
colors. They match the precise lists of required joins in `EC1Joins` and
`EC2Joins`, which are copied from the absorption conventions.

### Large Z: EC1

If `|Z|≥(1−τ)m`, all four core blocks have size at least `(1−α)m`.
Assign all `16h` exceptional vertices to W. The six prescribed core joins
remain exclusive; only pairs involving an added vertex can fail.

### Small Z: EC2

If `|Z|≤τm`, then

`|W|≥(2−τ)m−8h`.

The internal-matching cleaning argument is applicable because the needed
condition is only

`2s≤|W|+min(|X|,|Y|)`,

not `|W|≥2L`. This distinction matters. It yields an exclusive green clique
W' satisfying the weaker, convenient bound

`|W'|≥(2−τ)m−58h`.

Retain X and Y, split W' into two parts whose sizes differ by at most one,
and assign all other vertices to the X block. Each of the four retained
cores has size at least `m/2` and at least `(1−α)m`; the number of vertices
outside them is at most `τm+80h`.

The same construction directly handles the clique core from the
classification. `finite_ec2_of_weak_clique_core` and
`QuantitativeCliqueCore.toEC2` are checked in `CliqueExtremalEC2.lean`.

### Intermediate Z: EC3

If `τm≤|Z|≤(1−τ)m`, use the order W,X,Y,Z and assign all `16h` exceptional
vertices to W. Calling the resulting sizes A,B,C,D gives the exact identity

`A+D=2m+8h`.

The checked numerical argument proves the stronger bounds

- `min(A,B,C)≥(1−7μ/10)m`;
- `D≥2μm`;
- `A≥max(B,C,D)+2μm`;
- `A+D≤(1+μ/5)2m`.

These imply the absorption theorem's `4/5`, `3/10`, and single-μ margins.
The stronger margins also leave room for cluster rounding and discarded
clusters when returning to the original graph.

## 5. The ordered-pair error bound

`FinitePartitionExtension.lean` constructs a full partition from any
disjoint core family by assigning every outside vertex to one chosen block.
It proves exact block cardinalities, the outside cardinality, and existence
of a label function whose fibers are exactly the resulting blocks.

For any two unions of blocks A and B, assume a relation holds on their core
subsets. If at most e vertices have been added to either side and the ambient
vertex set has N elements, then the number of failing ordered pairs is at
most

`2eN`.

Indeed, every failure has a newly added first or second endpoint. The union
bound gives at most `e|B|+|A|e≤2eN` pairs.

In our finite host `N=4m`, this is `8em`. EC1 and EC2 use the lower bound
`m/2` on every core; EC3 uses the lower bound `μm`. The checked arithmetic
budgets are:

- `128hm≤α(m/2)²` for EC1;
- `8em≤α(m/2)²` if `e≤τm+80h`, for EC2;
- `128hm≤δ(μm)²` for EC3.

`extended_exclusive_densities` applies these bounds uniformly to all
required joins. Therefore no density assertion is supplied as an extra
unproved hypothesis in the final finite endpoint.

## 6. Checked density transfer to the host graph

`LiftedExclusiveDensity.lean` is also checked. Let the source reduced
partition be T on a finite type K, and inject K into the t original cluster
indices. Image each block, assign every omitted cluster to block 0, and
replace cluster indices by the union of their host vertex sets. This is
exactly the construction used by `HostBlockLifting.lean`.

Suppose:

- every source block has at least `μm` vertices, and `t/5≤m`;
- at most `θt` clusters were omitted;
- at most `θt²` ordered cluster pairs are irregular;
- source exclusive failures have relative bound β;
- the reduced-edge density threshold is d;
- `β,d≤α/100` and `1000θ≤αμ²`.

For any required join, let A,B be the new cluster-union sizes, A₀,B₀ their
source sizes, e the omitted cluster count, and b the irregular pair count.
The pure real inequality checked in Lean is

`2dAB + βA₀B₀ + 2et + b ≤ (α/4)AB`.

The first two terms are at most `(3α/100)AB`. Since
`A,B≥μt/5`, the last two terms are at most `3θt²≤(3α/40)AB`.
These constants sum to less than `α/4`.

On a jointly regular pair whose completed reduced color is exclusive k,
the other two original host color densities are below d; hence color k has
host density at least `1−2d`. The checked transfer theorem accounts for
source failures, omitted clusters, and irregular pairs, and handles equitable
cluster sizes between w and 2w. The result is host density at least `1−α`
on every required join, expressed as the exact finite neighbor-count sum
used by the absorption interfaces.

## 7. Check status

The following final declarations have clean standard-axiom audits:

- `quantitative_complete_three_color_classification`;
- `quantitative_finite_stability_of_noCM`;
- `quantitative_finite_stability`;
- `lifted_exclusive_density_budget`;
- `lifted_exclusive_densities`;
- `HostReducedData.to_host_extremal`.

Their logs contain only the standard permitted axioms
`propext`, `Classical.choice`, and `Quot.sound`. No added axiom, `sorry`,
`native_decide`, or forbidden transparency option is used in these sources.
The exact Ramsey statement still requires the final whole-theorem composition
and its unchanged reference-checker verdict.

## 8. Combined host transfer façade

`HostExtremalTransfer.lean` combines the checked partition, size and density
transfers for one common lifted partition. Its endpoint
`HostReducedData.to_host_extremal D p hc` concludes `HostEC1 ∨ HostEC2 ∨ HostEC3`
from the regularity/completion record D, the explicit `TransferParameters`
record p, and the proper host edge-coloring hypothesis hc. It introduces no
additional hypotheses. All four façade audit prints have exactly the three
standard permitted axioms. The host partition error is bounded by `5θM`;
`100000000θ≤α` and `1000000θ≤μ` imply the balanced and EC3 size budgets.
