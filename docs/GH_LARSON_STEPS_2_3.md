# Exact Larson original payoff: Remark 4.4 item 4-1 steps 2/3

Source archive: `Woodin44-Item4-Steps2-3-Verified.zip`, commit
[8706e3e](https://github.com/Infinilux/ultimate-l-lean/commit/8706e3e8d0c64b85d5fe62d08a6113d48c42f679).
SHA256: `6d1662f5a11c48ef1a6f8219ea30ed764052e39272c566be437b0ce91a23880c`.
Lean 4.36.0, YesMetaZFC `fdf328e5e071457225cbe981b98f7091b7e341b5`.

- Step 2: `gh_larson_direct_row_exact_of_low_product` and
  `gh_larson_comparison_row_exact_of_low_product` produce the exact old-game
  payoff with no winning strategy for II on the same S and E, given the
  actual low wide-ordinal product and the indicated Boolean rows.
- Step 3: `gh_larson_9_4_of_strong_ordinal_code` uses actual ordinal
  determinacy, the literal legal move ordinal D below theta, exact run
  soundness, generic coverage, and no winning strategy for II to construct
  a positive ordinary Suslin projection for the same E.
- `gh_larson_original_payoff_direct_projection` and
  `gh_larson_original_payoff_comparison_projection` connect these
  two steps. The final hypotheses include the product low bound and
  `GhOrdinalDeterminacy`; these are not discharged here.
- Step 1 (actual low code / actual low wide ordinal bound for the original
  seed witness) is still independent. No proof of Remark 4.4 as a whole or
  unconditional positive tree is claimed.

The archive contained 1201 local Lean modules; 1013 module names already
existed in the repository. The 188 missing sources, including the two
original audit-entry modules, are integrated byte-for-byte. The one
existing source delta was changing a private theorem to public in
`UltimateL_WoodinOrdinaryMeasures`; no other archive source uses it, so
the current repository definition is retained. Audit entries preserve the
archive checks in the repository-wide CheckExternal.

See [direct](../src/References/Woodin/UltimateL_WoodinGHLarsonOriginalPayoffProjection.lean),
[comparison](../src/References/Woodin/UltimateL_WoodinGHLarsonComparisonPayoff.lean), and
[the game-to-tree theorem](../src/References/Woodin/UltimateL_WoodinGHLarsonStrongProjection.lean).

## Independent replay

All 188 recovered modules replayed successfully using `lean -DwarningAsError=true` in a separate checkout with existing compiled dependencies. The actual original-payoff audit printed precisely the standard three axioms in all ten results, not `sorryAx`. See [strict replay](../verification/GH_LARSON_STEPS_2_3_REPLAY.log) and [original payoff audit](../verification/GH_LARSON_CheckGHLarsonOriginalPayoff.log). The separate full-repository runner has not executed due to GitHub billing/spending-limit restrictions; see [the actual run](https://github.com/Infinilux/ultimate-l-lean/actions/runs/51561700065).

## Remaining actual low-bound route

[Larson, *An Introduction to AD+*, §§7.10(2b), 7.13, 9.6](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=19) gives the correct route through a genuinely stronger constructibility degree parameter, rather than inferring the width bound from countability of each coordinate. [Ketchersid, *More structural consequences of AD*, Theorem 3.5, §5.3 Theorem 5.13 and Corollary 5.14](https://citeseerx.ist.psu.edu/document?doi=750868d62152107dfce61694fdaf19b842f039fc&repid=rep1&type=pdf) supplies the pointed-perfect-tree real coding argument for the quotient: on a positive subset fix one natural-number position in the stronger local model's canonical countable code, then use a pointed perfect tree as a real code for the corresponding original-S-degree function. The upper bound follows when the actual S code is nonmaximal; a larger T may be used to encode the quotient but the original S degrees and E are retained. In the maximal case the wide quotient can instead equal Θ (Ketchersid Theorem 5.16). Boundedness of S or OD(real) alone does not ensure nonmaximality.

An actual possible nonmaximality test is to exhibit a Suslin tree for the two-real relation y ∉ L[S,x]. Its sections are nonempty since each local ZFC real collection is countable in the ambient AD model. Coding the tree by an ordinal set T and retaining S would let L[T,S,x] recover a branch for each x (otherwise an inner well-founded rank would contradict an ambient branch), yielding a genuinely new real over L[S,x]. One still has to establish that this specific relation has such a tree in the target N, or give another actual stronger parameter. The high-rank fixed-marked case does not let us assert that all smaller marked-model sets have trees. This is a suggested route, not a proved theorem.
