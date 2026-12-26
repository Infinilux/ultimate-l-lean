# Default-branch integration review

This candidate starts at the independently replayed release `06e6783e9a88055f7b6e9bf021636a9c04424922`, and records the preceding main commit `a191ccdbadf6bf6634fc0827e5a9469e717b42cc` as a merge parent. Neither pinned revision nor existing branch history is rewritten. All 5,424 existing release modules under `src/` are byte-for-byte unchanged. The seven Lean modules which were only on main are added unmodified and registered in the entry point and Lake configuration. In particular, the literal Π₂ theorem entry is retained. The main-only documentation is also retained.

The two histories had 13 textual merge conflicts and 19 common Lean modules whose versions differed, including scoped forcing and rank-bound definitions that the verified release deliberately factors into additive compatibility modules. Blindly choosing the newer main versions or concatenating their declarations could cause duplicate declarations and break the checked dependency graph. For this candidate the pinned release versions are authoritative. The alternate paper-side versions remain accessible at the preceding main commit; maintainers should review any desired follow-up ports separately. This candidate does not claim to have independently replayed each of those alternate presentations together.

## Checks performed in preparing this PR

- `python3 scripts/check_layout.py`: passed for the candidate with 5,431 registered source modules.
- The new `scripts/check_all_axioms.py` generates a Lean audit that selects all registered project modules by exact module origin and traverses all constants, including definitions and instances; `collectAxioms` checks transitive dependencies. A small independent Lean 4.36.0 test passed on standard declarations and failed as intended on a custom axiom and on a missing module.
- Full candidate compilation and the full all-declaration audit have not been replayed in this PR preparation. The existing [pinned independent release verification](https://github.com/Infinilux/ultimate-l-lean/blob/06e6783e9a88055f7b6e9bf021636a9c04424922/verification/FINAL_RELEASE.md) establishes the exact release only. A fresh build of this candidate is required before asserting the additional main-only modules are compatible.
- No changes to GitHub Actions workflows or locked dependency versions.

## Maintainer review

The proposed Apache-2.0 project license must be accepted by the maintainers and applicable copyright holders; the upstream YesMetaZFC license and notices remain intact. Do not rewrite commit authorship or publish additional personal contact details without the affected contributor's consent.
