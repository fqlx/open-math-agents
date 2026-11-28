# Complete checked proof of the large-even Erdos556 variant

The original theorem is fully proved in Lean:

```lean
∀ᶠ n : ℕ in Filter.atTop, Even n →
  SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph n) 3 = 2 * n
```

This is the Benevides–Skokan theorem for sufficiently large even cycles.
It is a formalization of their known 2009 result.

## Complete proof and verification

`WholeCombined.lean` is the expanded, self-contained source ending in the
exact original `OMA.solution`. All 115 local modules are expanded into
20,158 lines (912,565 bytes). It passed a direct Lean check with the axiom
report:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`whole_expanded_check.log` contains that complete check's diagnostics.
`OriginalAbsorptionAudit.lean` and `RefinedWholeAudit.lean` independently
check the original target using the modular and revised four-lemma
assemblies. All absorption and stability lemmas are proved; none remains
as an assumption of the final theorem.

The unchanged project reference checker also accepted all five exact
submission files: the R3 reduction and R3.H1, R3.H2, R3.H3, and R3.H4.
The raw results are `refined_r3_verdict.json` and
`refined_r3_h1_verdict.json` through `refined_r3_h4_verdict.json`.
Every verdict reports kernel acceptance with only the same three axioms.
`COMPLETE-PROOF-CHECKPOINT.json` records the source hashes and verdicts.

## Submission route

The full expanded source exceeds the site's 512 KiB limit for a single
submission file. Every file in the complete four-lemma route under
`submissions/` fits the unchanged limit:

| File | Contents | Bytes |
|---|---|---:|
| R3 | Reduction and sharp lower bound | 19,570 |
| R3.H1 | Complete EC1 absorption proof | 267,663 |
| R3.H2 | Complete EC2 absorption proof | 31,156 |
| R3.H3 | Complete EC3 absorption proof | 123,434 |
| R3.H4 | Regularity, completion, finite stability, host transfer | 503,008 |

The three absorption bodies are the already accepted R1.H1/H2/H3 bodies,
with the import and exact target redirected to the definitionally
identical R3 steps. H4 is independent of the absorption proofs.

[Parent reduction PR #14823](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14823)
contains the checked revised R3 reduction. At this checkpoint the PR is
open and its remote CI is queued. The site requires the parent reduction
to merge before the four step proof PRs can be opened. Their complete,
locally accepted sources are published here and ready for that stage.
Local kernel and reference-checker acceptance do not assert a remote
merge or a completed site status.

## Reproduction and explanation

The checked environment is Lean 4.33.1, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

In that formal-conjectures environment, with its dependencies built,
copy `WholeCombined.lean` into the checkout and run:

```sh
lake env lean WholeCombined.lean
```

Append `#print axioms OMA.solution` to request the axiom report. No custom
local proof modules are needed by the expanded source. To reproduce the
five project gates, place the R3 reduction under `reductions/` and the
four step files under `proofs/`, then run the unchanged `tools/check.sh`
on each file sequentially.

`WholeProofOutline.md` explains all stages of the mathematical argument
and records the paper sources and code provenance. Original author and
license notices remain in the proof sources.
