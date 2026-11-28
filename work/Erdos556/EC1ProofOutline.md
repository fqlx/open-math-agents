# Balanced EC1 absorption: proof and formalization checkpoint

This note describes the finite proof implemented in the `EC1*.lean` modules.
It concerns Benevides–Skokan Lemma 5 (balanced EC1 absorption), the catalog
substep `Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H1`.
It does not by itself establish the full Ramsey theorem: the separate
regularity/stability implication is still required.

## Finite statement

Let `m ≥ 10^9` and `α ≤ 10^−12`. A complete graph on `4m` vertices is
edge-colored with red, blue and green. Suppose its vertices are partitioned
into four blocks `W₀,W₁,W₂,W₃`, each of size at least `(1−α)m`, with density
at least `1−α` in the following six prescribed colors:

| Color | Paired blocks |
|---|---|
| Red (0) | 01, 23 |
| Blue (1) | 02, 13 |
| Green (2) | 03, 12 |

Then there is a monochromatic cycle on exactly `2m` vertices. The catalog's
color indices 1 and 2 are interchanged from the convention in this table;
the final interface explicitly performs that permutation.

Set `d = floor(m/100000)` and `e = 12d+24`. The checked numerical estimates
include `1000e ≤ m` and `100(e+6)+1000 ≤ m`.

## Exact cores

Every original block has size at most `m+3d ≤ 2m`. The missing-edge budget
in a prescribed pair is at most `d²`, so at most `d` vertices in either
direction have more than `d` missing neighbors. Remove these bad vertices
for all three partners of each block. The four remaining sets are disjoint,
have total loss at most `12d`, and have at most `d` holes per vertex into
each prescribed partner.

Assume there is no monochromatic `C₂ₘ`. Two vertex-disjoint cross edges of
a wrong color would connect the two dense components of that color. In
each component an even path with prescribed endpoints and roughly `m`
vertices can be chosen. Together with the two cross edges those paths give
exactly `C₂ₘ`, a contradiction. The prescribed-endpoint paths are proved
directly using Hall's theorem and large common neighborhoods.

Consequently each wrong-colored cross graph has a vertex cover of size at
most two: choose one edge and remove its two endpoints. There are twelve
wrong-color pair choices, so deleting at most 24 further vertices makes
all six prescribed joins complete. Call the resulting cores `Kᵢ`. Their
global complement has size at most `e`, and every core has size at least
`m−e`, in particular at least `m/2+8`.

Checked modules: `EC1Cleaning`, `EC1DensePaths`, `EC1OddPaths`,
`EC1CrossEdges`, `EC1Pattern`, `EC1ExactCores`, `EC1Parameters`,
`EC1CoreReduction`.

## Six special types and ordinary vertices

For each color, its prescribed joins have two disjoint components. A
special type consists of vertices having at least four neighbors in each
of two specified core sides belonging to different components. There are
two such types for each color, hence six types in total.

Two distinct vertices of the same type force `C₂ₘ`. If their orientations
agree, use two even core paths; if they disagree, use two odd core paths.
Thus each type contains at most one vertex outside the cores, and the set
`F` of special vertices has size at most six.

Every nonspecial outside vertex is assigned to one core. A finite
three-color degree calculation shows that some assignment misses at most
twelve prescribed-color neighbors in each of the other cores. Adding all
such vertices produces disjoint enlarged blocks `Tᵢ` covering the
complement of `F`. The total number of ordinary added vertices is at most
`e`.

Checked modules: `EC1HubTypes`, `EC1DegreeTypes`, `EC1RegularPartition`.

## Packing around an internal path

The main packing lemma uses two complete-join cores, small ordinary
exceptions with at most twelve holes, and small designated exceptional
sets. Given a path with `2t` edges in the first core, capacities
`|X|+|S| ≥ m+t` and `|Y|+|T| ≥ m−t` suffice for `C₂ₘ`.

Neighbor pairs for exceptional vertices are chosen by Hall's theorem and
ordered degree conditions. Each exception becomes a two-edge path unit.
The prescribed internal path is one further unit. Remaining core vertices
are singleton units. The complete core join connects alternating units
into an explicitly embedded cycle with exactly `2m` vertices.

The terminal balanced variant allows at most two weak special vertices on
one side and at most one on the other, each having four neighbors. A
general variant permits up to six designated vertices on either side,
with degree at least `10(e+6)+10` into the opposite core.

Checked modules: `EC1PathUnits`, `EC1BilateralPacking`, `EC1NeighborPairs`,
`EC1PackedSlots`, `EC1PackedCycle`, `EC1ExceptionPacking`, `EC1PartPacking`,
`EC1BalancedPacking`, `EC1GreenPacking`, `EC1PathPacking`.

## The main size case

If two enlarged blocks have at least `m` vertices, balanced packing applies.
Otherwise suppose one block has size `m+a`, with `a≥0`; its three
color partners have sizes `m−d₀,m−d₁,m−d₂`. Here `1≤dᵢ≤e` and

`d₀+d₁+d₂ = a+|F|`.

Erdős–Gallai applied inside the large block's core gives a color `i` and a
path with exactly `2dᵢ` edges. Indeed, if all color-i paths had at most
`2dᵢ−1` edges, summing the three edge bounds would contradict the number of
edges in the complete core, whose size is much larger than `6e`.

If `dᵢ≤a`, pack that path directly against its partner. If `dᵢ>a`, assign
each special vertex a color in which it has at least `10(e+6)+10`
neighbors in the large core. Such a color exists by the degree sum and
the size of the core. The three required counts are `dᵢ−a` for color `i`
and `dⱼ` for the other two colors. Their sum is `|F|`, so one color meets
its count. Color `i` uses the prefix path of `2a` edges and fills its
partner to `m−a`; either other color fills its partner to `m` and uses a
singleton internal path. The packing lemma finishes both cases.

Modules: `EGMinimal` (unchanged audited Erdős–Gallai proof bodies with
narrow imports), `EC1CorePaths`, `EC1PositiveCase`.

## Terminal sizes and the internal-edge parity lemma

If every enlarged block has size below `m`, their deficit sum and
`|F|≤6` force three cases: four specials and all deficits one; five specials
with deficits `2,1,1,1`; or six specials.

Two distinct types of the same color, together with any edge of that color
inside any core, force `C₂ₘ`. The internal edge flips the parity of one
prescribed-endpoint path. The formal proof constructs the three endpoint
patterns (same first side, same second side, opposite sides), then all four
hub orientations and all four possible locations of the internal edge.

Thus a color with two special vertices has no edges inside any core.
All three colors cannot be doubled, because every core contains two
vertices and their edge needs a color. This rules out the six-special
case. With five specials, exactly two colors are doubled and their
special classes are disjoint; all cores are cliques in the remaining
color. Every permutation of the colors lifts to a permutation of the
four-block pattern, so the doubled colors may be named red and blue.

With four specials, two types in one color give opposite weak hubs for
some paired blocks, and balanced packing finishes. With five, the paper's
sixteen orientation cases give either a balanced certificate or a
green-path certificate. In the latter case a green `P₃` is available in
the appropriate core clique. Both certificates have been converted to
actual cycle embeddings.

Checked graph/parity modules: `EC1InternalPaths`, `EC1Claim23`,
`EC1SpecialSets`, `EC1FourHubs`, `EC1FiveExceptions`.
Finite and normalization modules: `EC1TerminalCertificates`,
`EC1FiniteTypes`, `EC1BlockCounts`, `EC1SpecialTransport`.
Final assembly modules: `EC1CertificatePacking`, `EC1TerminalCase`,
`EC1Absorption`; the parent agent owns the exact catalog interface and
reference-check submission.

## Primary source and differences in implementation

F. S. Benevides and J. Skokan, *The 3-colored Ramsey number of even
cycles*, Journal of Combinatorial Theory, Series B, DOI
https://doi.org/10.1016/j.jctb.2008.12.002, Section 7 (Lemma 5), especially
Claims 20 and 23 and Figure 3. Local primary text:
`benevides_skokan_2008.pdf` and `benevides_skokan_2008.txt`.

The formal proof uses conservative fixed constants, short prescribed-endpoint
paths, and two-endpoint covers of wrong-color graphs. These choices avoid
unnecessary near-spanning path and sharp star-cover lemmas. The finite
certificate follows the paper, correcting its duplicated link label in
subcase 2b: the second green-exclusive link is `r₂–Z`.

Every completed module is audited with `#print axioms`; only the standard
Lean axioms `propext`, `Classical.choice`, and `Quot.sound` occur. A module
listed as an assembly component should still be checked against the final
reference build before a catalog acceptance claim is made.
