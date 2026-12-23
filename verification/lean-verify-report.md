# Pre-Submission `lean-verify` Report — JSP-000388 (Erdős Problem #477)

## Verdict

**Verification passed.**

At immutable proof commit **`ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab`** (`https://github.com/haoruilee/jsp-000388-lean`, PR #1 server-signed merge `6309d72094d022ac43f5605fd2a78d839cbc64a6`, identical git tree, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #477** (`JSP-000388`) and its monomial variant via a clean-room elementary proof for $f(X) = X^{101}$:

1. **Exact `FormalConjectures` theorems (`Challenge.lean` / `Solution.lean`)**:
   - `Erdos477.erdos_477 : ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ, ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2`
   - `Erdos477.erdos_477.variants.monomial : ¬ ∀ (k : ℕ), 2 ≤ k → letI f : ℤ[X] := Polynomial.X ^ k; ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2`
2. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000388Audit.ambient_erdos_477`
   - `JSP000388Audit.ambient_erdos_477_monomial`

All targets build cleanly (`lake build JSP000388 Challenge Solution verification.SemanticBridge`, 6,218 jobs, `219.97s` wall, `8,002,788 KB` peak RSS; zero errors, zero warnings outside the intended `Challenge.lean` `sorry` stubs), pass `lake env lean --trust=0 -DwarningAsError=true` across all 8 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 7 non-Challenge leaf modules (`Greedy`, `DetMethod`, `CurveBound`, `SurfaceBound`, `Main`, `verification.SemanticBridge`, `Solution`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 4 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `6309d72094d022ac43f5605fd2a78d839cbc64a6` add only documentation, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000388` (`problems/catalog-0301-0400.md`) records Erdős Problem #477 (*"Can the integer value set of a polynomial have an additive complement giving each integer exactly one representation?"*, proposed no later than 1980).
   - `Challenge.lean` and `Solution.lean` match `FormalConjectures/ErdosProblems/477.lean` (`Erdos477.erdos_477` and `Erdos477.erdos_477.variants.monomial`) verbatim using pure Mathlib `v4.36.0` imports (`Mathlib.Algebra.Polynomial.Eval.Defs`, `Mathlib.Algebra.Polynomial.Degree.Defs`, `Mathlib.Data.Set.Prod`).
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) machine-checks both pure-Mathlib statements under strict standard axioms.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab` and server-signed PR #1 merge `6309d72094d022ac43f5605fd2a78d839cbc64a6` (`git rev-parse` tree equality verified).
   - `lake build JSP000388 Challenge Solution verification.SemanticBridge` (6,218 jobs) succeeded with 0 errors and only the intended `Challenge.lean` `sorry` warnings (zero `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 8 non-Challenge `.lean` files.
   - `leanchecker` exited with code 0 on all 7 non-Challenge leaf modules (`Greedy` `1.90s`, `DetMethod` `2.21s`, `CurveBound` `3.00s`, `SurfaceBound` `10.49s`, `Main` `2.26s`, `verification.SemanticBridge` `1.99s`, `Solution` `1.94s`; umbrella `JSP000388.lean` declares zero constants and only re-exports `JSP000388.Main`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 886d1c086b3f2fc49ba4447bdd3a8ccef004dd139eb41945b3bea03bf93d54ec`, run at identical-tree merge `6309d72094d022ac43f5605fd2a78d839cbc64a6`) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 4 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000388` (`problems/catalog-0301-0400.md`) and `FormalConjectures/ErdosProblems/477.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 8 non-Challenge `.lean` files, `leanchecker` passed on all 7 leaf modules, and both `con-ron` and `nanoda_bin` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000388.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `776d5bd6e40f5c7a3185c5c62f83ae302448a8fb361172a9c1fc79f6300de161`
- `lake-manifest.json`: `33869832b45f5afd99f3b0eac9f3f872935d2c9e727054ea90ffc0789447d42d`
- `JSP000388.lean`: `7e938ea04070934b537fcdde32bff5129f3370d2736401e810719de0c3769896`
- `JSP000388/Greedy.lean`: `084bbd0c6c7bac93284da389226741134dff9cc153940d7e0f3497c884a028f5`
- `JSP000388/DetMethod.lean`: `2f159c021bbdfe243f61c4bcc3bdb941fc889903cb9cbdce4f84773c0b2730c2`
- `JSP000388/CurveBound.lean`: `15e71a906ff8413f5d8c638c3e9a5b9164e07fd45351fa9acdaf740e6167cc28`
- `JSP000388/SurfaceBound.lean`: `dc9d2823a3db1aacf1698751c1c7b733abc2f9b1cb9d1e76deff2af36e4aae5c`
- `JSP000388/Main.lean`: `040e100cf5cb6f0595a8e9d9480ef4522ccb935b71dc919db9311c6cd7526883`
- `verification/SemanticBridge.lean`: `b9f1c458f02ed55ccbf11f03b31ef93333be4c81ee7bc126a482fcb1979e9b74`
- `Challenge.lean`: `ca9695574bf963b6d92667796aed7ac2cc9560294416086624cf2d48358ca26b`
- `Solution.lean`: `3cd88a38f8e188457f4fdf31b1a8f13ae669888cdecdb502b7c3811987ca5970`
- `comparator.json`: `1d7a94ff56acb026fc9beb958b637b4274326bf3f00375ac0879ef6f97db0be1`
- `formalization.yaml`: `fea7bfa60074034915819de5adb3ee13de5fd9e7c9814639f9ab265e56c4e8e3`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos477.erdos_477` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos477.erdos_477.variants.monomial` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000388Audit.ambient_erdos_477` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000388Audit.ambient_erdos_477_monomial` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
