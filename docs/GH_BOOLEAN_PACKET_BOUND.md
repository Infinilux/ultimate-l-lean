# Actual bounded pure Boolean packet for the Larson route

The newly proved [module](../src/References/Woodin/UltimateL_WoodinGHBooleanPacketBound.lean) keeps the exact `GhLocalBooleanRow` and both actual prefix tables. Its main results are:

- `gh_ordinal_pair_uniform_bound`: the project's absolute canonical ordinal pair code on a bounded square has a uniform strictly smaller bound in any containing infinite cardinal greater than omega;
- `gh_boolean_packet_bounded`: given the actual row vertex bound δ and mode m below such a cardinal κ, build τ<κ and one ordinal subset P⊆τ encoding the original row and its actual tables, not merely an unspecified ordinal code;
- `gh_boolean_packet_fields_in_seed`: if that literal P is in the already fixed relative seed model L[S], all original fields are actually there; no modification of S is needed;
- `gh_bounded_boolean_packet_seed`: construct the seed L[P] for the same packed row and obtain each of the original field memberships constructively.

Lean 4.36.0 strict replay succeeded; [all five theorem audits](../verification/GH_BOOLEAN_PACKET_BOUND.log) depend on the standard three axioms only. This is new mathematical source, not just a reconstruction of the old archive. See [local AD+](GH_ITEM3_CLOSED.md) for the actual compression starting point and [Larson steps 2–3](GH_LARSON_STEPS_2_3.md) for the exact game and tree endpoints.

The missing final low bound is not asserted: a bounded ordinal set P can still be a maximal constructibility-degree parameter. If a legitimate limit of Suslin cardinals κ below the target Θ bounds the compressed δ, the code now genuinely stays below κ, permitting the bound route in Ketchersid §5.3 Corollary 5.15. Otherwise the real-named narrow-address route needs the truth- and witness-preserving local chart, or another actual nonmaximality argument. In particular, arbitrary real-named global carrier T does not imply the quantifier witnesses exist inside each L[S,x], and arbitrary ordinal-definable norm does not alone yield a positive tree.
