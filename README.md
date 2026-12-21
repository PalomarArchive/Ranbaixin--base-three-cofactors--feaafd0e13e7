# A cofactor bound for a cubic congruence in base three

For a prime satisfying \(3^{p-1}\equiv1\pmod{p^3}\), suppose that the order of 3 modulo \(p\) is \(d=6\cdot3^k\) with \(k\ge2\). Write \(e=3^k\). The formal result gives
\[
(3d+1)p^3\le3^e+3^{(e+1)/2}+1.
\]
This is a necessary condition in one family of orders for [MathOverflow 516909](https://mathoverflow.net/questions/516909). It leaves existence unresolved.

The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/pull/11606) asks for existence. The order restriction addresses the additional question about obstructions. The noncube statement alone also follows from Fermat’s last theorem for exponent three by taking differences of consecutive cubes. The proof below uses elementary divisibility instead.

The [proof](PAPER.md) also treats all odd \(e=2m+1>1\). Theorem 3 keeps lower-order factors when they occur. The specialization in Corollary 4 has only the exact-order cyclotomic layer.

| Paper | Lean declaration in Solution |
| --- | --- |
| Lemma 1 | `SplitThree.no_cube` |
| Lemma 2 | `SplitThree.residual` |
| Theorem 3 | `SplitThree.cofactor` |
| Corollary 4 | `SplitThree.prime_power_bound` |

`ExactOrder` says the given exponent is the least positive period. The last two theorems state divisibility of \(p-1\) by the period separately. The four declarations in [Challenge.lean](Challenge.lean) are statement templates. The complete proofs in [Solution.lean](Solution.lean) use the pinned Lean 4.35.0 and Mathlib dependencies.

~~~sh
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
~~~

Ranbaixin is the author and responsible maintainer. OpenAI Codex using GPT-6.3 Astra developed the elementary argument, Lean implementation and draft. See [metadata](formalization.yaml) and the [Apache 2.0 license](LICENSE).
