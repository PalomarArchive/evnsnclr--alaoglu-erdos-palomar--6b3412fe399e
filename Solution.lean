/-
Adapted from FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean,
lines 181–185, at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
The statement keeps its name and binders. Imports and documentation
have changed and the catalogue attributes have been omitted.
-/
module

public import AE.H1
public import AE.Original

/-!
# Two rational powers of distinct primes

The primary proof in Solved Conjectures v1.2.0 combines Michael Bisbjerg's
reduction with OpenAI's ordinary four exponentials theorem and @ppleskov's
rational-exponent argument by factorization and inversion.
-/

public section

namespace ColossallyAbundantNumber

theorem alaoglu_erdos_prime_powers_rational_conjecture (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  exact OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.main
    OMA.fourForR1 OMA.originalH2 p q x hp hq hpq hr₁ hr₂

end ColossallyAbundantNumber
