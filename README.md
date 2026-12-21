# A valuation obstruction for a cubic congruence in base three

Suppose a prime \(p\) satisfies \(3^{p-1}\equiv1\pmod{p^3}\), with the order of 3 modulo \(p\) equal to \(6e\) for odd \(e\ge9\). Then \(6v_3(p-1)<e\). This gives a necessary condition for [MathOverflow 516909](https://mathoverflow.net/questions/516909). Existence remains open here.

The proof starts with two integer carries that force an exact equality and then an impossible residue. [The paper](PAPER.md) includes a quantitative comparison with the earlier size test, distinguishing preliminary integer counts from prime counts.

| Paper | Lean declaration in Solution |
| --- | --- |
| Theorem 1 | `SplitThree.forbidden_progression` |
| Theorem 2 | `SplitThree.factor_height` |
| Theorem 3 | `SplitThree.order_height` |

The first theorem concerns arbitrary positive steps \(H\ge4\) divisible by \(3W\). The second applies to odd integers. The third uses `ExactOrder` for the least positive period and states its divisibility into \(p-1\) explicitly. The prior [cofactor development](https://github.com/Ranbaixin/base-three-cofactors/tree/cec26e65b951ad8ac14eabdedc84bd8995593340) supplies the lifting lemma, elementary period descent, factorization and selection argument. The new obstruction is independent of the earlier noncube proof.

`Challenge.lean` contains statement templates. See [Solution.lean](Solution.lean) for complete proofs.

~~~sh
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
~~~

Ranbaixin is the author and responsible maintainer. OpenAI Codex (GPT-6.3 Astra) developed the new argument, formalization and draft. The [metadata](formalization.yaml) identifies the reused work. The project uses the [Apache 2.0 license](LICENSE).

## Pre-submission checks

An OpenAI Codex research agent developed the argument and formalization. A separate Codex session checked the three statements against the text, independently recomputed the integer counts in Section 3 and replayed the Lean comparison with six kernels. The comparison uses local statement templates in Challenge.lean. The proof terms are in Solution.lean. No human peer review is claimed.
