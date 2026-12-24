# Steel DMT §6.6(c): fixed signed projections through the cofinal tower

[Steel, DMT, Lemma 6.6 and its use in Case 1](https://math.berkeley.edu/~steel/papers/dm.pdf#page=30)
uses a cofinal family of bounded countable stationary-tower stages. For
the two fixed parameters of Case 1 we need the actual sets on the union
of the stage real spaces, not the stronger full Wadge initial-segment
assertion from §6.6(c).

In `UltimateL_WoodinGHSteelCofinalProjection`,
`gh_steel_cofinal_signed_union` proves that, on the raw limit's actual
Baire reals, the image of the fixed ground projection and its relative
complement are exactly the unions of the respective checked ground
tree projections in the bounded forcing extensions.

* Each bounded presentation is built from its actual tower generic.
* The constant-class map agrees literally with the bounded-stage
  constant representatives. For every bounded stage, its collapse
  reads both tree signs, including on its new reals.
* Every raw limit real has a bounded-stage real representative;
  both projections therefore include exactly the specified literal
  points. The argument needs no global well-foundedness.

The concrete forcing hypothesis on the pair is the same exact forcing
cover as in the preceding single-stage theorem, now on the selected
cofinal bounded towers. The remaining Case 1 claim is a different
statement: matching the real union and the requisite ordinal cut to a
prescribed ordinary symmetric collapse for a small continuation.
This module makes no such assumption or claim.

Checked with Lean 4.36.0 and `-DwarningAsError=true`. The exported
endpoint's axiom audit reports only `propext`, `Classical.choice`,
and `Quot.sound`.


## A matched symmetric collapse and actual ordinal agreement

`UltimateL_WoodinGHSteelAlignedSymmetric` proves the existential
part of the comparison: rather than assume a matching relation,
`gh_steel_build_matched_symmetric_at` constructs the cofinal tower and
an actual matched finite-support product collapse. It obtains the
common-collapse condition set from the literal bounded generics,
constructs its generic over the countable tower extension, and reads
the real set of the resulting product generic from its canonical
finite-prefix name. The result is the **same set** as the reals of the
collapsed tower rank cut in a common full ambient presentation. The
proof also gives a literal point in that rank cut for a prescribed
accessible ground ordinal, and its two images in the common model
are equal.

The hypotheses for the combined endpoint are a countable ground ZFC
presentation with the existing measurable budget, an increasing
internal sequence of Woodins, standard ground natural numbers, and an
accessible queried ground ordinal. The argument does not select a
match for an arbitrary previously supplied symmetric generic. In
particular, equality of these real sets does not yet prove the Case 1
cross-small-forcing generic absoluteness claim. The two exported
endpoints are strict (Lean 4.36.0); their axiom audits consist of
`propext`, `Classical.choice`, and `Quot.sound`.
