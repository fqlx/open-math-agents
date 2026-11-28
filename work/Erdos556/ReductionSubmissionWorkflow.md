# Submission order for the completed R3 decomposition

The four step proofs should be submitted only after the revised parent reduction
has actually merged into upstream `main`. Local preparation and checking can be
completed beforehand.

## Evidence from the current upstream implementation

The canonical protocol is generated from
[lib/join.ts](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/lib/join.ts).
The current source describes a reduction as creating its independently solvable
steps after acceptance and requires one new file per pull request. Its fetched
Git blob SHA was `6de9cd1b15df28419fcdda160e5f3abea64659dc`.

[tools/lint.py](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/tools/lint.py)
resolves a step by reading its defining reduction file. If that file is absent,
the step is unknown and the error explicitly says that it needs its reduction
merged first. The current fetched blob SHA was
`47e12d674130b3271cea937cc6b0409771cd7652`.

[check-proof.yml](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/.github/workflows/check-proof.yml)
requires exactly one changed file relative to the PR's base, and permits a new
proof, reduction, or statement file. Its current fetched blob SHA was
`4fae001ee37ca1939c5f26e07aab927b2a77c91f`.

[tools/verdict_one.sh](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/tools/verdict_one.sh)
accepts contributions only into `main` and rechecks the submission with trusted
code against the latest upstream reduction files. Its current fetched blob SHA
was `94a1ea13113d5b66e21cc010e1a808446ae972b7`.

## Consequence

An independent proof PR opened before the parent reduction is merged would lack
its target step. Including the pending reduction and a proof in one PR would
violate the one-file rule. A stacked PR targeting the reduction branch would
not have the required `main` base. None of these is a supported submission path.

The supported sequence is:

1. Complete all local proof checks and preserve the four finished files.
2. Update the existing unmerged R3 reduction PR with the reviewed four-hypothesis
   version, retaining a one-file diff against `main`.
3. Confirm that the revised reduction has merged and that upstream contains the
   intended four hypothesis statements.
4. Refresh the base and submit the four finished proofs as four separate
   one-file PRs into `main`, following the ordinary step/lease protocol.

The mathematical proof is already complete independently of this submission
order. This ordering is necessary for the site's target resolution and merge
workflow; it does not add a mathematical assumption.

The direct site text endpoints were inaccessible to this analysis session, so
the protocol was verified from their current upstream source using read-only
GitHub fetches. No checker, workflow, PR, issue, comment, or lease was modified.
