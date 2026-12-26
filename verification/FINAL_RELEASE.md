# Verified Poveda release

## Scope

This final integration combines the existing §3.7 derivation with the actual fixed-model SCS/trace-separation result to instantiate the two corollaries. See [`UltimateL_PovedaFinal.lean`](../src/Integration/UltimateL_PovedaFinal.lean). Corollary 3.9 explicitly retains `Consistent conjectureTheory`. This is the formalization of the paper's specified trace and corollary claims, not an unconditional inconsistency assertion or a proof of all results in Woodin's lecture notes.

## Exact source and reproducibility

The verified integration builds on the repaired references candidate [bc9b3e2](https://github.com/Infinilux/ultimate-l-lean/commit/bc9b3e2df3ee91242f8aaa2edb14805f507039df), with 74 added Lean source modules (the necessary §3.7 dependency closure, two additive compatibility modules, and one final aggregation) and registration updates. No original verified source module was changed to integrate the final result. The original historical archive remains a source handoff, not a substitute for the integrated workspace.

Lean 4.36.0, pinned YesMetaZFC revision `fdf328e5e071457225cbe981b98f7091b7e341b5`.

| Check | Independent cloud result |
| --- | --- |
| `lake update` | exit 0 |
| `python3 scripts/check_layout.py` | exit 0 |
| `lake --wfail build` | exit 0 |
| `lake --wfail build ExternalProofs` | exit 0, 18,678 build jobs |
| `lake env lean -DwarningAsError=true CheckExternal.lean` | exit 0, 4,794 printed axiom-dependency entries, no nonstandard axioms or `sorryAx` |
| Independent final source replay and endpoint audit | both exit 0 |

The independent cloud run finished 26 December 2026, 09:57 China time. These are the results of our independent cloud execution, not a claim that GitHub's Actions workflow ran on this release branch. Source contents were checked against the pinned Git blobs and the exact local integration. The final aggregation additionally enforces an axiom whitelist at compile time.

Independent audit: [`SecondReleaseAudit.log`](SecondReleaseAudit.log).

## Attribution

Alejandro Poveda, [The Failure of the Ultimate-L Conjecture](https://arxiv.org/abs/2612.36019); John Steel, *The Derived Model Theorem*; W. Hugh Woodin's [2019 lecture notes](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf). The Lean proof implementation and auxiliary constructions are attributable to this repository's contributors. See [source correspondence](../docs/collab-source-map.md) and [history](../docs/history). [YesMetaZFC LICENSE](../third_party/YesMetaZFC/LICENSE) and [NOTICE](../third_party/YesMetaZFC/NOTICE) are preserved. A separate project-level license has not been chosen; the dependency license is not a blanket license for the original formalization.
