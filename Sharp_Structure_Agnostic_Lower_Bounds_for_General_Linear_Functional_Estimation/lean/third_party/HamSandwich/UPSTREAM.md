# HamSandwich: Lean 4.33 adapted copy

Origin: https://github.com/akopjan/HamSandwich
Commit: `76202dbbb6610ffcebbccfbf7a56f833a4c2a376`.
License: Apache 2.0; LICENSE and author headers are retained unchanged.
Upstream Lean/Mathlib: 4.28.0. This copy uses Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

The user authorized the port and axiom audit on 2026-10-22. Execution used only
GPT/Codex; no historical authoring model was invoked.

All 186 nested modules and the umbrella module are included. None is omitted.
They use `module`, `public import`, and a blanket `@[expose] public section`.
Future upstream changes must be reapplied beneath these headers.

Compatibility changes preserve mathematical statements: updated morphism and
finite-sum APIs, explicit type/coercion annotations, earlier elaboration/simp
behavior where needed, `convert!`/`using!`, and explicit existing arguments in
place of brittle automated searches. The compatibility options affect
elaboration, not kernel checking. The existing Mathlib backports are retained
under separate names; see renames.json. The umbrella module was added explicitly
to the Lake globs as well as its submodules.

The final 1,376 theorem/lemma header comparison agrees after recorded API names
and proof-term spelling normalization, except an equivalent set-predicate
notation in continuousOn_coneTail. HeaderEquivalence.lean proved that change by
Iff.rfl. No theorem conclusion or hypothesis was weakened.

Verification on 2026-10-22:
- All 187 modules compiled in both the isolated compiler build and the Lake build.
- Full Lake build passed (8,893 jobs, including pinned dependencies).
- CanonicalBorsukAudit.lean checked the literal Mathlib Euclidean sphere and the
  ordinary antipode, without an assumed topological theorem.
- Its two axiom reports contain only propext, Classical.choice, and Quot.sound.
- Joint import of Mathlib, HamSandwich, Causalean, and StatLean passed using the
  packaged artifacts; the Borsuk–Ulam axiom report stayed standard.
- Strict module-header check passed. Comment-aware source scan found no sorry,
  admit, new axioms, native_decide, unsafe declarations, or kernel-check bypass.

No .lake build output is part of the source copy. Ignored local build caches may
be populated normally. The source files, license, and exact pins are sufficient
for a fresh build: lake update; lake exe cache get; lake build HamSandwich.
To repeat the canonical audit: lake env lean CanonicalBorsukAudit.lean.
The project-specific detailed logs, source snapshots and failure records are in
formalization/ports/HamSandwich in the consuming manuscript workspace.

This library does not by itself prove the manuscript's signed-weight measurable
bisection theorem. That theorem needs the dominated-convergence/Borsuk–Ulam
bridge, including its zero-dimension case; it must not be assumed as a premise.
No complete manuscript result is certified by this dependency's verification.
