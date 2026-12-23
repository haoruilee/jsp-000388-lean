module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import JSP000388

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000388 (Erdős Problem #477)

Verifies that `JSP000388` proves the exact textbook pure-Mathlib statements from
`FormalConjectures/ErdosProblems/477.lean` with strictly standard axioms.
-/

@[expose] public section

namespace JSP000388Audit

open scoped Polynomial

theorem ambient_erdos_477 :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 :=
  JSP000388.erdos_477

theorem ambient_erdos_477_monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f : ℤ[X] := Polynomial.X ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  JSP000388.erdos_477_monomial

/-- info: 'JSP000388Audit.ambient_erdos_477' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_477

/-- info: 'JSP000388Audit.ambient_erdos_477_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_477_monomial

end JSP000388Audit
