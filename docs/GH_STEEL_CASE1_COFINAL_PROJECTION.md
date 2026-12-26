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


## HC* and the actual least-stage query

The full product extension can have reals outside the symmetric
union, so “hereditarily countable there” is not the right domain for
the Case 1 test. `gh_steel_selected_hc_image` decodes exactly the HC
objects with a rooted real code in the selected real set. For a
member-full comparison it constructs the lower collapse from the
actual selected upper code. The validity test is still checked with
all the lower reals, not just the selected ones. Its two-predicate
formula consequence is `gh_steel_selected_hc_truth_image`.

`ghSteelSelectedFirstRead_m` uses that domain, with a closed
first-order formula for the first relative witness stage. Both
existence at the layer and earlier absence transport via
`gh_steel_selected_first_stage_image`, and
`gh_steel_selected_first_read_image` transports the actual matrix
read without requiring the compared structures to agree above the
saved height. The same selected real set is the input; this is not a
claim that arbitrary competing product extensions already agree on
their relative hierarchy.

These endpoints strictly compile in Lean 4.36.0 and use no
`sorry` or axiom beyond the standard trio.


## Exact signed parameters in the actual common model

`gh_steel_stage_extension_in_common` recovers each bounded generic
as a literal set in the common extension and constructs its full
forcing-extension map there. The raw cofinal tower has no new
natural numbers. Using its literal constant representatives,
`gh_steel_matched_stage_real` identifies an entire bounded-stage
real graph with the corresponding collapsed raw-limit graph, not
just a finite prefix.

`gh_steel_construct_matched_signed_parameter` applies this to
either fixed parameter of Case 1. The positive projection of its
actual checked ground tree, restricted to the symmetric real union,
is constructed in the product extension and is **equal as a set** in
the common ambient to the collapsed raw constant image of the
ground parameter. The negative checked tree gives the literal
relative complement there. The hypotheses require that the ground
parameter is a subset of the ground real set, the tree data are
accessible, and the exact fixed pair covers each bounded stage. No
agreement of parameter sets is assumed.

These outputs concern one actual matched product and cofinal tower.
They do not yet compare the same first-witness statement after every
possible small continuation. All three exported endpoints pass
strict Lean 4.36.0 and use only the standard axiom trio.


## Symmetric-name decision for the literal Case 1 formula

`ghSteelCase1SymmetricQuery_m` computes both predicate sets by
projection of the original checked ground tree triples onto R*.
This is essential: the lifted real sets are not treated as
checked ground parameters. It constructs the actual relative seed
and runs the HC* first-stage query. The displayed matrix can read
both lifted predicates and the original checked parameters.

`gh_steel_case1_query_same_symmetric_product` applies the
top-condition theorem of the canonical bounded-prefix name to this
exact query. It proves equality of answers for any two generics
for the **same ground product**, with their actual canonical real
sets. This directly verifies the symmetric-name decision step. The
additional transport between products based on different ground
models (after small continuation) is not asserted. Strict Lean
4.36.0 with the standard axiom trio.


## The native first read at the saved height

`gh_steel_selected_first_read_when_all` identifies, with the exact
same least level and matrix, the selected formula and the preceding
standard HC formulation when the selected set is all reals.

For the actually matched collapse, `gh_steel_matched_first_seed`
constructs the two relative seeds and proves their literal equality
in the common model. `gh_steel_matched_first_ground_points`
constructs simultaneous exact representatives of the whole
finite row of old reals in the actual native rank cut. Given the
aligned parameter rows and the first stage in the symmetric model
at an accessible `β` below the budget,
`gh_steel_matched_first_read_at` obtains the cut ordinal from the
actual matching theorem and proves agreement of the first-stage
matrix. No agreement above the saved height is needed.

This is the saved-level comparison, not the assertion that every
fresh-ground product after a small continuation has the same
canonical R*. The latter needs a comparison compatible with all
sufficiently long finite prefixes. These endpoints strictly compile
on Lean 4.36.0 with the standard axiom trio.


## Actual fresh-ground transport of closed symmetric queries

`gh_steel_symmetric_checked_after_small` consumes the coherent
first-block absorption with equality of the **canonical symmetric
real sets**. It transports any closed same-name formula with its
finite literal checked row after the passed small forcing to an
actual fresh symmetric product. Both products may have unrelated
full real sets; absorbing the actual small generic matches R* and
the checks. Same-ground homogeneity removes the particular old
product generic selected by absorption.

For Case 1 this applies both to the literal tree-based membership
query and to `ghSteelCase1SymmetricStage_m`, the closed assertion
that a specified checked ordinal is the first witness stage. This
assertion computes the actual two lifted sets and does not reuse
a check name for either lifted predicate.

The remaining native-tree-production issue is to obtain the actual
small-quotient comparison for the specific intermediate shell filter
and ambient stationary extension used by the factory, or specialize
the factory to comparisons for which that quotient is constructed.
This transport theorem does not assert that an arbitrary commuting
full map is a small forcing inclusion. Strict Lean 4.36.0 checks and
the standard axiom trio apply to the new transport endpoints.



### The literal shell generic and the closed witness-section assertion

`steel_native_pair_probe_with_quotient_l` retains the existing
signed-tree construction, but passes its genuine intermediate quotient
to the generic comparison. It uses the filter actually read from the
given copied shell, not a replacement selected through one positive
condition. `NativeShellFactor` exposes the old-index dense basis,
accepted top, actual quotient generic and the full isomorphism over
every lower value. The former probe endpoint is unchanged as a
corollary.

`gh_steel_checked_top_shell` proves preservation of an arbitrary
closed symmetric-real test along precisely this quotient. It restricts
the quotient to its small dense basis with the top adjoined, preserves
all checked lower values under the dense isomorphism, then uses
literal fresh-ground absorption. In particular a real which is new
over the original ground but already belongs to the lower extension
is allowed as a checked parameter in the comparison.

`ghSteelCase1SymmetricChosen_m` is the stronger closed assertion
required for extracting a witness: it computes the two lifted
predicates from the actual trees and says that the exact section
defined by the fixed matrix at the saved first level itself
satisfies the original HC witness formula. The assertion does not
replace this section by an arbitrary successful set. To finish
Case 1 one must still transfer the section to the ordinary ground
test through its raw cofinal tower, use that test in both signed-tree
premises, and lower the resulting witness into the required Hom
pointclass.


### Exact witness in the native rank cut and literal high tail

`gh_steel_matched_extract_chosen` transfers the successful section itself
from the matched symmetric collapse into the actual native rank cut,
once the two finite rows, including the saved height, align. It gives
both the original two-predicate HC truth and membership of exactly that
set by the ordinary first-read formula, for every real of the cut.

`gh_steel_checked_high_tail` preserves the literal checked high Woodin
sequence through an actual small generic, coordinate by coordinate.
The small Woodin proof needs standard natural numbers, not external
accessibility of every Woodin height. Both continuations can therefore
use the checked images of the same high ground sequence rather than
unrelated newly arranged sequences.
