# Complete checked proof of the large-even Erdos556 variant

The original theorem is fully proved in Lean. `WholeCombined.lean` is the
self-contained expanded source ending in the exact original `OMA.solution`.
It has passed a direct Lean check with only propext, Classical.choice, and
Quot.sound. It exceeds the site's512KiB submission-file cap, so the complete
four-lemma submission route is provided in `submissions/`.

`RefinedWholeAudit.lean` separately applies the revised reduction main to all
four actual proved lemmas. Its exact original theorem also passed the Lean
kernel and the same three-axiom audit. `RefinedReduction.lean` passed the
unchanged project reference checker; see `refined_r3_verdict.json`.

Every proof file in `submissions/` fits the512KiB limit. The three absorption
bodies are the already reference-accepted R1.H1/H2/H3 bodies, with only the
import and exact target redirected to the definitionally identical R3 steps.
The independent R3.H4 file contains the entire regularity, connected-matching,
completion, finite stability, and host-transfer proof, with no absorption
hypothesis. Exact project checks for these R3 leaf files are being completed.

The site requires the parent reduction to merge before its step proof PRs
can be submitted. The readable full proof, all four completed leaf sources,
and their unconditional composition are available here meanwhile.

Versions: Lean4.33.1; formal-conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53;
Mathlib0df444a360eaa60ab8c11dca51a86af692955474. To reproduce the expanded
check in that formal-conjectures checkout, run `lake env lean WholeCombined.lean`
after copying the file there; append `#print axioms OMA.solution` to request
the axiom report. Custom local proof modules are not needed for this file.

`WholeProofOutline.md` gives the mathematical argument and full provenance.
This is a formalization of a known theorem of Benevides and Skokan(2009).
