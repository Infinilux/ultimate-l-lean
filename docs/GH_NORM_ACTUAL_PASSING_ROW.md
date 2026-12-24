# Woodin 4-1-1①: actual passing row

**Verified endpoint.** `gh_norm_hard_packed_passing` constructs a single real oracle satisfying the exact `GhNormCertPassingRow` interface. The inputs are the fixed test `x,f,g`, the actual `GhSlidingHard` case, the explicit `GhNormThetaZero` hypothesis and an original generator for the ambient model. The conclusion uses the original fixed witness's genuine global signed Wadge minimality in the ambient model, not a new minimum inside a countable hull. This is the passing-row half of certificate existence, not the whole of Remark 4.4.

- The contributor's `gh_norm_hard_fixed_od_real` and `gh_norm_real_named_reflection` are reused from the verified A1/A2 archive at `51c8d46e`. The conditional certificate interfaces come from `ea1c1272`; the new construction does not assume the interface it proves.
- `gh_norm_actual_generator_seed`: start with an original generator (not assumed to be the successful graph); its signed Wadge cone yields a real-named seed for the very same ambient model.
- `gh_norm_hard_certificate_window`: reflect the *fixed* ordinal-definition formula in a true Jensen stage with a native recursion certificate. Compile its stage read with the common interpreter from `588268d`. It reads the same original witness on **all** real inputs.
- `gh_norm_external_eval_on_pair`: tag the raw diagram in one lane, and the unique pair of local stage and ordinal names in another. The external code remains the pair of the original real row and the real input; renaming local objects does not change it. Neither the original real set nor the certificate is a free argument of the four-slot template.

**Not proved here.** A passing oracle need not be a canonical legal oracle. One must still (i) choose a suitable least legal main graph and genuine key within its signed degree window; (ii) verify the same three-real legality template on the chosen oracle and for arbitrary competitors and match it to the extensional-agreement theorem. No whole-paper conclusion or Suslin tree follows from this commit alone.

**Checks.** Lean 4.36.0 with warnings treated as errors, on the integrated new modules. The final theorem's axiom audit gives only `propext`, `Classical.choice`, and `Quot.sound`. No new axiom or placeholder was introduced. GitHub CI for the whole repository is a separate check.
