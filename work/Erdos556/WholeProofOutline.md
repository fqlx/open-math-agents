# The Benevides–Skokan theorem for large even cycles

## Statement and verification status

The target is the eventual exact equality

\[
  R_3(C_n)=2n\qquad\text{for every sufficiently large even }n.
\]

Here the Ramsey number concerns edge colorings of complete graphs in which
each edge receives exactly one of three colors. Containment means a
subgraph copy, not an induced copy. This is
the theorem of Benevides and Skokan [BS09, Theorem 1]. The Lean target is

```lean
∀ᶠ n : ℕ in atTop, Even n →
  multicolourRamsey (cycleGraph n) 3 = 2 * n
```

**Verification checkpoint.** The complete original theorem has passed
Lean kernel checks in three assemblies: the modular
`OriginalAbsorptionAudit.lean`, the expanded `WholeCombined.lean`, and the
revised four-lemma composition `RefinedWholeAudit.lean`. In every case the
audited axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
All mathematical dependencies are proved, including all three absorption
cases. The unchanged project reference checker has also accepted the
revised R3 reduction and each of its four exact step proof files.

The expanded source exceeds the site's 512 KiB limit for one submission
file. The complete four-lemma route in `submissions/` meets that limit for
every file. Parent reduction PR #14823 is submitted; its remote CI and
merge are pending at this checkpoint. The site's workflow requires that
merge before the four step proof PRs can be opened. This is a publication
dependency, not an unproved mathematical hypothesis.

The exposition follows the actual formal dependencies. The extremal
patterns and absorption strategy originate in [BS09]. The reduction from
almost complete graphs to complete multicolored graphs follows Letzter
[L, Sections 2–5]. The quantitative constants and several finite proofs
below are the versions established in the accompanying Lean development.

## 1. The sharp lower bound

Write \(n=2M\), with \(M\ge2\). On \(4M-1\) vertices take four blocks
\(A,B,C,D\), each of size \(M-1\), and three additional vertices
\(r,b,g\). Color all edges inside a block red. Between blocks use

| Color | Complete joins |
|---|---|
| Red | \(AB,CD\) |
| Blue | \(AD,BC\) |
| Green | \(AC,BD\) |

Join \(r\) to every block vertex in red. Join \(b\) to every block
vertex and to \(r\) in blue. Join \(g\) to every other vertex in green.

Deleting \(r\) from the red graph leaves two cliques of order
\(2M-2\), together with isolated vertices. A red cycle through \(r\)
uses a path in just one such component, so has at most \(2M-1\)
vertices. The same argument applies to blue after deleting \(b\), and
to green after deleting \(g\): the nontrivial remaining components lie
on two blocks, while the earlier hubs are isolated. Consequently there
is no monochromatic \(C_{2M}\).

Restricting this coloring handles every smaller complete graph. Thus
\(R_3(C_{2M})\ge4M\). The checked `rc4_lower` construction supplies this
argument; `MatchingStability.ramsey_from_upper` combines it with the eventual
upper bound, including the infimum definition of the Ramsey number.

## 2. The three host configurations

For the upper bound, start with a three-coloring of the edges of \(K_{4M}\). All
patterns permit a permutation of the three colors. For a partition
\((A,B,C,D)\), let the **six-join pattern** mean the table above, with
every indicated bipartite density at least \(1-\rho\).

The three absorption hypotheses are:

* **EC1:** all four sizes are at least \((1-\alpha)M\), and the
  six-join pattern has error \(\rho=\alpha\).
* **EC2:** the same four size bounds hold, but the required dense joins
  are red \(AB\), blue \((A\cup B)C\), and green
  \((A\cup B)D\), again with error \(\alpha\).
* **EC3:** the six-join pattern has error \(\delta\), and
  \[
  \begin{aligned}
  \min(|A|,|B|,|C|)&\ge(1-4\mu/5)M,\\
  |D|&\ge\mu M,\\
  |A|&\ge\max(|B|,|C|,|D|)+\mu M,\\
  |A|+|D|&\le(1+3\mu/10)2M.
  \end{aligned}
  \]

EC1 and EC2 each force \(C_{2M}\) for sufficiently small positive
\(\alpha\) and sufficiently large \(M\). EC3 has the quantifier order
\(\exists\mu_0>0\), then for every \(0<\mu\le\mu_0\) there is a
\(\delta_0>0\) and a size threshold working for every
\(0<\delta\le\delta_0\). Preserving this order is necessary when
choosing the regularity parameters.

## 3. Connected matchings and the reduced multicoloring

A connected \(k\)-matching is a matching of at least \(k\) edges whose
vertices lie in one connected component. Its edges need not themselves
form a connected graph.

The checked cycle-embedding theorem states: for \(d>0\) and
\(0<\gamma<1\), there is \(\eta>0\) such that, for every reduced
order \(t\), sufficiently large disjoint clusters of sizes \(w\) or
\(w+1\) support the following implication. If every reduced edge
represents an \(\eta\)-regular pair of density at least \(d\), and
the reduced graph contains a connected \(k\)-matching, then it embeds
every even cycle length \(n\ge4\) satisfying

\[
  n\le(1-\gamma)2kw.
\]

The proof constructs connecting walks between matching edges, reserves
vertices for the connections, and supplies adjustable alternating paths
inside the matched regular pairs. The integer path-length allocation
gives exactly \(n\), rather than merely a cycle of comparable length.
This is `connected_matching_cycle_embedding`.

Simultaneous regularity gives an equitable partition into \(t\) clusters,
with at most \(2\varepsilon t^2\) exceptional ordered pairs. All three
color graphs are \(2\varepsilon\)-regular on every other pair. Define
the reduced graph of color \(i\) to include every regular pair whose
color-\(i\) density is at least \(d\). Reduced pairs may carry several
colors. Since the three host densities sum to one and \(d\le1/3\),
every nonexceptional pair receives a color. The total ordered missing-pair
count is therefore at most \(2\varepsilon t^2\).

An adequately large reduced connected matching already finishes the
proof. The remainder assumes that every color avoids a fixed matching
threshold \(s\).

## 4. Completion with a controlled loss

The completion theorem retains all existing reduced colors. This is
stronger than recoloring an arbitrary completion and is crucial later.

First suppose the sum of missing degrees is at most \(D^2\). Delete
vertices with missing degree greater than \(D\). There are at most
\(D\) such vertices. On the remaining vertices, enlarge each color
graph maximally subject to containing no connected \(s\)-matching.
The enlarged graphs are allowed to overlap.

Two matching facts supply the structure. In a connected graph on at least
\(2q+2\) vertices with matching number at most \(q\), some vertex is
covered by every \(q\)-matching. Also, a graph maximal without a
specified-size matching is a clique joined to disjoint cliques. The
formal proofs derive both facts from Tutte's theorem: adjoining universal
vertices converts the size constraint to absence of a perfect matching;
a Tutte barrier is then preserved while filling all edges inside its
remaining components and all edges incident with the barrier. Maximality
forces equality with this filled graph.

Applied to each saturated connected component, this yields a **complete
blow-up of a star**: a head clique is joined to mutually nonadjacent tail
cliques. Moreover, at most one saturated component has fewer than \(s\)
vertices, because two such components could be joined without creating
an \(s\)-matching. On at most \(4s\) vertices, each color thus has at
most five components.

Take a maximal matching of pairs missing all three colors. Label each
endpoint by its three component labels, giving at most \(5^6\) ordered
types. In one fixed type, a missing pair in a common color component has
both ends in distinct tails. A finite cut of tail labels retains at least
one quarter of the pairs while making every left-to-right cross pair
missing that color. Applying this successively to the three colors
retains at least a \(1/64\) fraction. More than \(D\) retained pairs
would give a vertex more than \(D\) nonneighbors. Hence the missing-pair
matching has at most \(64\cdot5^6D\) edges.

Deleting its endpoints makes the multicoloring complete. Including the
initial cleaning, the total loss is at most

\[
  (1+128\cdot5^6)D=2{,}000{,}001D.
\]

Every original color edge survives on the retained vertices, and every
connected-matching exclusion survives. This is the checked finite
completion used in `MatchingStability.exists_complete_core`.

## 5. Quantitative stability in complete multicolorings

The finite classification takes a complete three-multicoloring on
\(4m\) vertices, \(h\ge1\), and \(m\ge1000h\), with no connected
\((m+h)\)-matching in any color. Put

\[
  s=m+h,\qquad r=m-4h,\qquad L=m-9h+1,\qquad U=m+h-1.
\]

### The exact induction and a large missing-color cut

The exact induction proves a four-block description on \(4q+1\)
vertices when no color has a connected \((q+1)\)-matching. Its immediate
consequence is that every complete three-multicoloring on at least
\(4q+1\) vertices has a connected \(q\)-matching.

The induction has two branches. A cut of sizes \(2q\) and \(2q+1\)
missing one color reduces to a two-color bipartite classification. Without
such a cut, every component supporting a maximum relevant matching is
large enough for the essential-vertex lemma. Delete one essential vertex
per color, apply induction on \(4q-3\) retained vertices, and use one
additional vertex to augment the resulting four-block configuration.
For this augmentation, complete joins supply the matching edges; in the
remaining case, unused vertices of a clique can be paired. This supplies
the extra matching edge without losing connectivity.

Quantitatively, unless a color has a missing cut with both sides at least
\(2r\), repeated essential-vertex deletion lowers its forbidden
threshold from \(s\) to \(r\) using at most \(s-r=5h\) vertices.
Doing this independently in all colors deletes at most \(15h\). More
than \(4r\) vertices remain, contradicting the exact matching theorem.
Thus a missing-color cut exists; trim both sides to exactly \(2r\).

### Rectangle or clique

The surviving cut has only two colors. If each color has edges in at
least two components, completeness of the bipartite graph forces a
rectangle: red joins \(XZ,YW\), blue joins \(XW,YZ\), and
\(|X|+|Y|=|Z|+|W|=2r\). If either color has all its edges in a
single component, its ordinary matching bound gives a small vertex cover
by König's theorem. Applying the corresponding second-color argument
gives a strip, with red \(XW\) and blue \(YW\), after any required
color relabeling. Both branches establish \(L\le|X|,|Y|\le U\).

In a rectangle with \(10h-1\le|Z|\le|W|\), the numerical bounds imply

\[
 \min(|X|,|Z|)+\min(|Y|,|W|)\ge s,
\]

and the analogous blue inequality. A red edge joining the two red
components would connect two disjoint matchings totaling at least \(s\)
edges. Thus every \(XY\) and \(ZW\) edge must be exclusively green.
The red and blue rectangle joins are exclusive as well. This gives a
four-class core with exactly \(16h\) vertices outside it.

For a strip, an internal red matching of \(s-|X|\) edges in \(W\)
could be augmented by matching all of \(X\) into unused vertices of
\(W\), provided \(2s\le|W|+|X|\). The result would be connected.
Therefore endpoints of a maximal red matching cover all red edges in
\(W\) using at most \(2(s-|X|-1)\) vertices. Delete the analogous
blue cover too. The remainder is an exclusive green clique of size at
least \(2m-58h+10\). Small-\(Z\) rectangles admit the same cleanup.

These arguments prove `quantitative_complete_three_color_classification`;
no complete-graph stability assertion is assumed as an axiom.

## 6. Turning finite cores into EC1, EC2, or EC3

Here use finite-stage errors \(a>0\), \(b>0\), and a separation
parameter \(\mu>0\), satisfying

\[
 a\le1/100,\quad \mu\le a/1000,\quad
 h\le\frac{am}{10^5},\quad
 h\le\frac{\mu m}{10^4},\quad
 h\le\frac{b\mu^2m}{10^5}.
\]

Write \(\tau=a/100\). For a four-class core:

* If \(|Z|\ge(1-\tau)m\), order the blocks as \((X,Z,Y,W)\).
  All have size at least \((1-a)m\). Assign the \(16h\) outside
  vertices to \(W\), obtaining EC1.
* If \(|Z|\le\tau m\), clean \(W\) to an exclusive green clique
  \(W'\) of size at least \((2-\tau)m-58h\). The actual capacity
  condition is \(2s\le|W|+\min(|X|,|Y|)\); a stronger bound on
  \(|W|\) is unnecessary. Split \(W'\) into almost equal halves and
  use block order \((W'_0,W'_1,Y,X)\), with colors
  \((\text{green},\text{red},\text{blue})\). Assign all leftovers to
  \(Y\). The order uses the rectangle's red \(YW\) and blue
  \(XW\) joins. For the direct clique-core alternative, whose joins
  are red \(XW\) and blue \(YW\), use \((W'_0,W'_1,X,Y)\) and
  assign leftovers to \(X\). Both constructions give EC2.
* In the intermediate range, use \((W,X,Y,Z)\), colors
  \((\text{blue},\text{green},\text{red})\), and assign outside
  vertices to \(W\). The resulting sizes satisfy
  \[
  \min(A,B,C)\ge(1-7\mu/10)m,\quad D\ge2\mu m,
  \]
  \[
  A\ge\max(B,C,D)+2\mu m,\qquad
  A+D\le(1+\mu/5)2m.
  \]
  These stronger EC3 margins leave room for host rounding.

Exclusivity includes absence of both other colors. Adding \(e\)
exceptional vertices can spoil at most \(2e\cdot4m\) ordered pairs:
every failure has an exceptional endpoint. In EC1 and EC3, \(e=16h\).
In EC2, \(e\le\tau m+80h\). The displayed budgets, together with
core sizes at least \(m/2\) or \(\mu m\), give relative errors
\(a,a,b\), respectively. This proves the complete finite endpoint
`quantitative_finite_stability`.

## 7. Returning to the host graph

Embed the finite core of order \(4m\) into the \(t\) clusters. Form
host blocks by taking unions of clusters, assigning every unused cluster
to block zero. If cluster sizes lie in \([w,w+1]\), put

\[
 E=w(t-4m)+t.
\]

For each source block \(T_j\), its host block \(U_j\) satisfies
\(w|T_j|\le|U_j|\le w|T_j|+E\), and
\(wm\le M\le wm+E\). Under
\(t-4m\le\theta t\), \(wt\le4M\), and \(t\le\theta M\),
we have \(E\le5\theta M\). Balanced sizes with error \(\alpha/2\)
transfer with error \(\alpha\) when \(2E\le\alpha M\).
The stronger EC3 bounds transfer to the stated host EC3 bounds when
\(10E\le\mu M\).

For densities, exclusivity resolves a possible completion pitfall. On a
regular reduced pair that is exclusive in color \(i\) after completion,
neither other original reduced color was present. Both other host color
densities are therefore below \(d\), so color \(i\) has density at
least \(1-2d\).

Let \(A,B\) denote the numbers of clusters in two lifted label unions,
and \(A_0,B_0\) their retained counts. The cluster-level deficit is
bounded by

\[
  2dAB+\beta A_0B_0+2et+q,
\]

where \(e\le\theta t\) is cluster loss and \(q\le\theta t^2\)
counts irregular pairs. Every required side has at least \(\mu t/5\)
clusters. If \(\beta,d\le\rho/100\) and
\(1000\theta\le\rho\mu^2\), this deficit is at most
\((\rho/4)AB\). Cluster weights lie between \(w\) and \(2w\),
so the factor four converts this to host density at least \(1-\rho\).
The proof uses \(\rho=\alpha\) or \(\delta\), as appropriate.

## 8. Exact cycle absorption

### EC1: exact cores, exceptional vertices, and path units

The finite proof works with \(\alpha\le10^{-12}\), \(M\ge10^9\),
\(d=\lfloor M/100000\rfloor\), and \(e=12d+24\). Remove vertices
having more than \(d\) wrong neighbors in a prescribed pair. At most
\(12d\) vertices are removed overall. Two independent wrong-color cross
edges would join prescribed-endpoint paths in the two dense components
of that color into \(C_{2M}\). In its absence, deleting at most two
endpoints for each of twelve wrong-color choices gives four exact cores,
with at most \(e\) vertices outside them.

There are six special types, two per color. A special vertex has at least
four appropriately placed neighbors in each of two different core
components. Two vertices of one type create the desired cycle by even
or odd prescribed-endpoint paths, so each type has at most one vertex.
Every remaining ordinary vertex can be assigned to a core while missing
at most twelve prescribed neighbors in each partner. The enlarged blocks
cover all but at most six special vertices.

The packing lemma converts each exception into a two-edge path, chooses
its distinct neighboring endpoints by Hall's theorem, and alternates
these units with an internal path and singleton core vertices. Complete
core joins close the units into exactly \(2M\) vertices.

Two enlarged blocks of size at least \(M\) immediately suffice. With
one larger block, write its excess as \(a\) and the three deficits as
\(d_i\); their sum is \(a+|F|\), where \(F\) is the special set.
The Erdős–Gallai path bound, summed over colors inside its large core,
produces a color-\(i\) path of \(2d_i\) edges. Either capacities already
permit packing, or the special vertices fill a deficient partner, using
the deficit identity and a majority-color assignment.

If all four enlarged blocks are deficient, \(|F|=4,5,6\). Two special
types of one color, together with an internal core edge of that color,
force a cycle by a parity-changing path construction. Six specials would
forbid all internal colors. Four give a balanced packing. With five,
the remaining color makes every core a clique, and a checked finite
orientation certificate gives either balanced packing or a prescribed
three-vertex path packing. All cases are discharged.

### EC2: two degree tests and a red finish

Let \(U=A\cup B\), and \(d=\lfloor M/1000\rfloor\). For blue
and green separately, collect all vertices with at least \(16d\)
neighbors of that color in \(U\). If either collection has at least
\(M\) vertices, its corresponding dense prescribed join supplies a
cycle: cleaning leaves ordinary centers with almost complete
neighborhoods, and Hall's theorem fills the gaps between cyclically
ordered centers, including the few exceptional centers.

Otherwise the union of the two collections has fewer than \(2M\)
vertices. At least \(2M\) vertices remain, each missing at most
\(32d\) red neighbors in \(U\). A second Hall construction in this
nearly complete red configuration produces \(C_{2M}\). The checked
proof uses \(\alpha=10^{-9}\) and handles intersections between these
sets explicitly.

### EC3: matching absorption or a clique closure

Clean the large block and its three partners using
\(d=\lfloor\mu M/1000\rfloor\) and
\(\delta\le\mu^2/10^{10}\). A sufficiently large internal matching
in either of the first two relevant colors is spliced into its dense
bipartite join to correct the imbalance and obtain exactly \(C_{2M}\).
Otherwise delete endpoints of maximal small matchings. The surviving
large block \(A_*\) is a clique in the third color. Vertices useful in
the earlier colors again give bipartite absorption if numerous enough.
The remainder gives disjoint sets \(A_*,Q,D\), together with a good
subset \(D_0\subseteq D\).

The decisive bounds include \(|A_*|\ge0.9M\),
\(12|Q|\le|A_*|\), \(|A_*|+|Q|\ge M+10d\), and
\(|D\setminus D_0|\le10d\). Each \(Q\)-vertex sees at least a
third of \(A_*\) and misses at most \(d\) vertices in \(D_0\);
each \(D_0\)-vertex misses at most \(d\) in either \(A_*\) or
\(Q\); every \(D\)-vertex sees at least a quarter of \(A_*\).
Their union has at least \(2M\) vertices. If \(|A_*|\ge2M\), its
clique already contains the cycle. Otherwise keep all of \(A_*\) and
select from the others to obtain exactly \(2M\) vertices, retaining as
many good \(D_0\)-vertices as possible. This preserves the displayed
bounds and the required degree conditions.

Bondy–Chvátal closure then adds, in order, \(A_*Q\), the missing
\(QQ\) edges, \((A_*\cup Q)D_0\), the missing \(D_0D_0\) edges,
all edges from \(D\setminus D_0\) to the resulting clique, and its
remaining internal edges. Each addition has endpoint degree sum at least
\(2M\). The closure is complete, hence Hamiltonian, and closure
preserves Hamiltonicity. The smallness condition \(12|Q|\le|A_*|\)
is essential and is explicitly derived from the removed matching
endpoints; it is not an extra assumption on the original coloring.

## 9. Parameter order and final composition

Choose \(\alpha>0\) below both balanced absorption thresholds and one.
Choose \(0<\mu\le\min(\mu_0/2,\alpha/200000)\), then obtain
\(\delta>0\) from EC3 absorption. One checked choice is

\[
\theta=\min\left(10^{-6},\frac{\mu}{10^6},
 \frac{\alpha\mu^2}{10^8},\frac{\delta\mu^2}{10^8}\right),
\qquad d=\frac{\min(\alpha,\delta)}{100}.
\]

Take embedding loss \(\gamma=\theta/4\) and its regularity constant
\(\eta\). With \(K=2{,}000{,}001\), set

\[
 \varepsilon=\min\left(\eta/2,
 \tfrac12(\theta/(8K))^2,\theta/2,1\right),\qquad
 \ell=\left\lceil8(K+3)/\theta\right\rceil.
\]

Regularity supplies \(\ell\le t\le B\). Choose \(M\) large enough
that every cluster exceeds the embedding threshold for every
\(t\le B\), and \(t\le\theta M\). Put

\[
 D=\left\lceil\frac{\theta t}{8K}\right\rceil,
 \qquad s=\lfloor t/4\rfloor+\lceil\theta t\rceil.
\]

The missing-pair count is at most \(D^2\), and \(KD+3\le\theta t\).
A connected \(s\)-matching embeds the desired cycle because
\(2M\le(1-\theta/4)2s\lfloor4M/t\rfloor\). Otherwise completion
and trimming to a multiple of four give \(4m\) vertices and
\(h=s-m\), with \(m\ge t/5\), \(1\le h\le10\theta m\),
\(1000h\le m\), and loss at most \(\theta t\).

`TransferParameters.regime` verifies all finite stability inequalities
with stage errors \(a=\alpha/100\), \(b=\delta/100\). The finite
alternatives transfer to the three host configurations, and absorption
eliminates each. Taking a maximum of the finitely many size thresholds
proves the eventual upper bound. Writing every sufficiently large even
\(n\) as \(2M\) and applying the lower construction gives the target
equality.

## Sources, code provenance, and audit boundary

**[BS09]** F. S. Benevides and J. Skokan, *The 3-colored Ramsey number of
even cycles*, Journal of Combinatorial Theory, Series B **99** (2009),
690–708. [Published article](https://doi.org/10.1016/j.jctb.2008.12.002).
Theorem 1 is the target; Lemmas 5–7 are the three absorption cases. The
local primary preprint is CDAM Research Report LSE-CDAM-2008-17.

**[L]** S. Letzter, *An improvement on Łuczak's connected matchings method*,
arXiv:2009.03119. [Author accepted manuscript](https://discovery.ucl.ac.uk/id/eprint/10148495/2/Letzter_matchings.pdf).
The completion argument follows its Theorem 2.1 and Section 4; the exact
finite induction follows Lemmas 5.1–5.2. Here the required matching
structure is proved directly from the available Tutte theorem, and all
quantitative transitions are supplied explicitly.

The code retains the following provenance:

* **@green-notes**, accepted PR #3417, commit
  `e9d2a42f3ec1204b160d967776d1811234930b92`: connected-matching cycle
  embedding. Only this proved embedding result is reused from the
  Łuczak development; no coefficient-two asymptotic Ramsey theorem is
  assumed.
* **@bmander**, PR #13771: simultaneous regularity and density lifting.
  The underlying Mathlib regularity development credits **Yaël Dillies
  and Bhavik Mehta**, with its Apache-2.0 notices retained.
* **@senamakel**: the accepted R1 lower construction and extremal
  interfaces. **@steveDOTdigital** and **@abduljaleel**: reused EC2 and
  complete-join infrastructure. The retained path and closure
  developments also preserve their **@hananzlt**, **plby/lean-proofs**,
  **@tgg6956g2z-bot**, and original author notices.
* **@fqlx**: the new EC1 proof, EC2/EC3 interfaces and repairs, direct
  Tutte and finite matching arguments, quantitative completion and
  stability, exact host transfer, numerical choices, and composition.

The main checked interfaces are:

| Link | Lean endpoint or source |
|---|---|
| Regularity | `IndexedCommonRegularity.lean` |
| Matching-to-cycle embedding | `connected_matching_cycle_embedding` |
| Completion | `exists_complete_core` |
| Complete finite classification | `quantitative_complete_three_color_classification` |
| Finite extremal alternatives | `quantitative_finite_stability` |
| Reduced-to-host dichotomy | `eventual_reduced_host_dichotomy` |
| Host transfer | `HostReducedData.to_host_extremal` |
| Absorption composition | `eventual_upper_of_absorptions` |
| Exact original theorem | `original_large_even_ramsey` |

The inspected dependency chain contains no remaining mathematical
assumption. All three absorption propositions are supplied by proved
modules; the original reduction supplies its proved lower bound, without
assuming its unresolved inputs. The exact revised R3 reduction and all
four completed R3 step files have passed the unchanged reference checker,
and their unconditional composition has passed Lean separately. The raw
verdicts and source hashes are recorded in `COMPLETE-PROOF-CHECKPOINT.json`.
Remote CI, merger of the parent reduction, and subsequent step PRs are
separate publication stages and are not claimed complete here.
