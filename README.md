# Two rational powers of distinct primes

**Lean 4.35.0 · Palomar candidate.** The original contributions are licensed under [Apache-2.0](LICENSE). The included third-party licenses and notices apply to their respective components.

For distinct primes $p$ and $q$ and any real $x$, if both $p^x$ and $q^x$ are rational, then $x$ is an integer. This includes zero and negative exponents. The statement about consecutive colossally abundant numbers is separate.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Sources and credit](SOURCES.md) · [Notices](NOTICE)

The theorem rules out a simultaneous tie at two distinct primes in applications where a tie forces a rational prime power at a nonintegral exponent. Researchers studying colossally abundant numbers can use this step separately from the remaining divisor-sum arguments.

## Argument

The logarithms of the two primes are linearly independent over the rationals. Any dependence would give an integral relation after clearing denominators. Exponentiating would give $p^a q^b=1$, which forces both exponents to vanish.

If $x$ is irrational, $1,x$ are also independent over the rationals. The ordinary four exponentials theorem applied to the two pairs would force a transcendental number among $p,q,p^x,q^x$. This contradicts their rationality.

Write $x=a/b$ with $b>0$. For the positive rational $r=p^x$ we have $r^b=p^a$. The exponent of $p$ in the prime factorization of $r$ is an integer, and multiplying it by $b$ gives $a$. Thus $x$ is that integer. The formal argument clears denominators and treats negative powers by inversion.

## Contribution

This is a port of the [v1.2.0 primary proof](https://github.com/evnsnclr/solved-conjectures/blob/b1096a67bf3052e6b97e72e974925eb353a126f7/results/alaoglu-erdos/lean/AlaogluErdos.lean), a verified corollary. Evan Sinclair Smith directed the integration with assistance from OpenAI Codex. The wider Solved Conjectures collection also acknowledges Anthropic Claude Code. Lagarias described the implication in 2001.

[LordMike’s R1](AE/Reduction.lean) combines [OpenAI's four exponentials theorem](AE/H1.lean) with [ppleskov’s original H2](AE/Original.lean). This port preserves that proof. [kimihiro64’s subsequent proof](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/618392ab5574bd173bad619dd1bdcf57c88180e1/AlaogluRatios.lean#L680-L741) proves the same statement by a different reduction using logarithm independence. It is credited as related work. The port does not import it.

## Reproduction

Use Lean 4.35.0 with the included manifest. The following is the intended clean Linux procedure with elan, git, Mathlib cache access and functioning bubblewrap namespaces.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The single admission in Challenge represents the statement to be checked. Solution is built separately. The comparator checks the named theorem and permits only `propext`, `Classical.choice` and `Quot.sound`. Palomar's workflow adds its independent checkers. Local checks do not confer a registry verdict. No external review or priority is claimed.
