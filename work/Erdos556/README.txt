Checked partial progress for Erdos556 large even cycles

These are reusable Lean modules, not a proof of the full Ramsey theorem.

ErdosGallaiAudit: extracted and axiom-audited Bondy-Chvatal closure, Dirac, and Erdos-Gallai path bound, with original provenance.
FourBlockPathSupport: independently checked path-to-cycle splice from abduljaleel note55332 and new finite embedding/path interface.
FourBlockHub: unconditional finite hub theorem with largest part at most2m+1.
MatchingSplice and EC3MatchingProof: new proof of the exact matching-absorption H2 proposed in PR14987, generalized to arbitrary vertex types.
EC3H3Counterexample: exact formal disproof of the H3 as printed in PR14987 head4f00d0cadbe90d5ce5a9f0cdfb30c3c56312fc49. This refutes that auxiliary statement, not the Ramsey theorem. A needed invariant12|Q|<=|A| is absent from that H3.

Every module listed in the manifest was kernel checked using Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Allowed axioms only. No sorry/admit/newaxioms/native_decide. Some modules use local imports; compile support files in this directory before dependents and include this directory in LEAN_PATH. They are development modules and are not standalone one-file LeftToSolve submissions.

The full target remains unproved. The original large-component case and unbalanced exact four-block case are not discharged by these modules. Work on a repaired EC3 absorption proof is separate and not assumed here.

Additional checked modules:
FourBlockRestricted: exact four-class interface, proving a monochromatic C2m for everym>=2 if all block sizes<=2m+1.
EC3SubsetSelection: keeps all ofA while choosingQ,D0,D to total exactly2m and retaining cardinality and exceptional-vertex bounds.
EC3DenseJoinProof: exact valid H1 of PR14987, using the accepted R2.H2 Hall argument with attribution.

A repaired full EC3 proof is under verification; it is not asserted by this checkpoint. These files were checked directly withLean and axiom audits; this checkpoint is not a new submission-checker verdict.
