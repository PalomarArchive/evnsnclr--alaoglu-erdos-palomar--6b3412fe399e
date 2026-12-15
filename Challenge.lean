/-
Adapted from FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean,
lines 181–185, at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
The statement keeps its name and binders. Imports and documentation
have changed and the catalogue attributes have been omitted.
-/
module

public import Mathlib

/-!
# Two rational powers of distinct primes

Alaoglu and Erdős asked in *On highly composite and similar numbers*
(1944), p. 449, whether a common exponent giving rational powers of two
different primes must be an integer. We take the exponent to be real,
as in Formal Conjectures. It can be zero or negative.

The two bases must differ. With one base, the exponent log 3 / log 2
gives the rational value 3 at base 2 and lies strictly between 1 and 2.
The question about ratios of consecutive colossally abundant numbers
on p. 455 is separate.
-/

public section

namespace ColossallyAbundantNumber

/-- If raising each of two distinct natural primes to the same real
exponent gives a rational number, that exponent is an integer. -/
theorem alaoglu_erdos_prime_powers_rational_conjecture (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  sorry

end ColossallyAbundantNumber
