# Coding the preliminary generic by actual symmetric reals

Steel–Trang, [AD+, Derived Models and Sigma1-reflection, p.1](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1),
defines the new pointclass using the symmetric class of sets hereditarily
ordinal-definable in the full collapse from old ground parameters, the
individual symmetric reals, and the symmetric-real set. Consequently the
small preliminary generic used in fresh-ground absorption must be
represented by genuine symmetric-real parameters before comparing these
classes.

This module proves that prerequisite in the actual fresh collapse.

1. `gh_countable_ordinal_mask_code` builds three Baire reals for an
   actual subset of a countable ordinal. The transported order on a
   numerical carrier and the marked fiber are encoded by genuine
   native real functions. `gh_countable_ordinal_mask_unique` recovers
   the unique *same* ordinal subset by uniqueness of native wellorder
   collapse; `gh_ordinal_mask_code_image` preserves that certificate
   in every full image of the stage. `gh_ordinal_mask_formula_iff`
   is its literal first-order set-theoretic formula.
2. `gh_small_generic_symmetric_real_code` starts with the actual
   preliminary generic g for the ground small poset Q and the actual
   fresh collapse over M[g]. It constructs the generic's actual set H
   and the original ground ordinal numbering of Q, then uses the
   actual first collapse prefix to count the first alphabet κ. All
   three real code functions are constructed in that prefix. In the
   full fresh extension, all three belong to the evaluated canonical
   symmetric-real object. The explicit first-order predicate
   `GhGenericMaskRead` uniquely specifies precisely the checked
   image of H from those reals and old ground parameters
   (`gh_generic_mask_read_unique`).

Together with the actual same-real result in GH_STEEL_JOINT_REAL_UNION,
this removes the obstacle of *coding* the preliminary generic by
authorized parameters. To finish invariance of the entire
ground-parameter HOD class, the next step is actual name evaluation
from the same ground names and this recovered H, then hereditary
definability and comparison of the principal AD+ models. Even that
does not establish old=new or Zhu's missing new-to-old reflection.

All public proof endpoints checked in strict Lean 4.36.0.
Their axiom audits contain only standard metatheory; no sorry.
