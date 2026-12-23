# Independent 3-Kernel Verification Report — JSP-000388 (Exact Commit `ffb615b32b40`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab`, identical tree to server-signed PR #1 merge `6309d72094d022ac43f5605fd2a78d839cbc64a6`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000388` / Erdős Problem #477).

- **Proof Commit A**: `ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`Solution verification.SemanticBridge -- Erdos477.erdos_477 Erdos477.erdos_477.variants.monomial JSP000388Audit.ambient_erdos_477 JSP000388Audit.ambient_erdos_477_monomial`, **4/4** target and bridge declarations present)
- **Export artifact**: `574,454,404` bytes (`10,924,214` lines), deterministic SHA-256 `0fcd239b7611c1d70092c483b31bfdbc144a66971aadc5686947632e8c4fcbf2` (verified identical across two exports: `16.52s` / `3,939,748 KB` RSS and `16.38s` / `3,939,688 KB` RSS; temporary NDJSON deleted after verification)
- **Axiom records in export**: `3` (`propext`, `Classical.choice`, `Quot.sound`, confirmed by `audit.py` and `#print axioms`)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **8/8** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **7/7** non-Challenge leaf modules:
  - `JSP000388.Greedy`: `1.90s`, `2,274,148 KB` RSS
  - `JSP000388.DetMethod`: `2.21s`, `2,213,472 KB` RSS
  - `JSP000388.CurveBound`: `3.00s`, `3,045,144 KB` RSS
  - `JSP000388.SurfaceBound`: `10.49s`, `4,240,788 KB` RSS
  - `JSP000388.Main`: `2.26s`, `3,008,672 KB` RSS
  - `verification.SemanticBridge`: `1.99s`, `3,009,120 KB` RSS
  - `Solution`: `1.94s`, `3,008,824 KB` RSS
  *(Umbrella `JSP000388.lean` declares zero constants — only `public import JSP000388.Main` — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`58.87s`**, peak RSS **`5,619,140 KB` (~5.36 GiB)**, **`con-ron: accepted 54030 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`31.89s`**, peak RSS **`947,752 KB` (~926 MiB)**, **`Checked 56079 declarations with no typechecker errors`** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `print_success_message: true`; 1 non-fatal pretty-printer notice: `"Unable to print axioms"`).

## Verified Declarations (4/4 Present in Export)

1. `Erdos477.erdos_477`
2. `Erdos477.erdos_477.variants.monomial`
3. `JSP000388Audit.ambient_erdos_477`
4. `JSP000388Audit.ambient_erdos_477_monomial`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 54030 declarations (--verified)
con_ron_time=58.87s rss=5619140KB
```

```text
Checked 56079 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=31.89s rss=947752KB
```
