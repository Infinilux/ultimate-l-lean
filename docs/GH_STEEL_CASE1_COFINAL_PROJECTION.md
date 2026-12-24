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
