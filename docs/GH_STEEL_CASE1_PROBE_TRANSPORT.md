# Steel §6.4 Case 1: actual quotient test and finite-prefix factor
`gh_steel_case1_tau_in_fresh_ground` constructs the matched native read in a genuinely small fresh ground, preserving the same source trees, ordinal stage, chosen formula and real parameter. `gh_steel_case1_shell_tau` composes two such constructions across the genuine dense-basis quotient. Its equivalence evaluates the actual real of the lower extension, including new reals, on both sides; it does not assume a generic absoluteness callback. Its schedule begins strictly above the lower-forcing cardinal bound and the quotient dense-basis bound.
 
`steel_native_pair_probe_with_checks_l` preserves the original entry points as special cases and additionally returns both exact signs on all reals of each examined generic extension. The callback receives the actual lower and upper checked-name evaluations from the existing native quotient, not hypothetical maps. The output tree pair has the same fixed original native payoff.
 
`gh_steel_collapse_drop_first` and `gh_steel_tail_prefix_map` construct the actual cons-based dense factor and its restriction to every corresponding native prefix. The finite-prefix name transport and equality of the two named symmetric-real unions are follow-up work. This does not by itself prove every Case 1 hypothesis or close §6.4.
 
All new proof entries pass Lean 4.36.0 with warnings treated as errors; audited axioms are `propext`, `Classical.choice`, and `Quot.sound` only.
