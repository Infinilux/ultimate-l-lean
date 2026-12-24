# Woodin 1.63: genuine arbitrary-ordinal Boolean code operations

Source: [Woodin's lecture notes, Theorem 1.63, Step 1](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=22).
The quotient there uses the class of actual well-founded infinitary Boolean codes,
not a merely arbitrary fixed formula with ordinal parameters. This packet constructs
the required genuine operations natively.

* `GHWoodinWideBorel`: extends the existing YesMetaZFC `Bgraft` and `Bjoin`
  construction from natural to arbitrary alphabets (basic leaves remain
  natural-word labels), preserving rooted, well-founded tree syntax.
  `gh_wide_bjoin_exists_l` gives an actual join and exact evaluation.
* `GHWoodinWideCode`: `gh_wide_btree_alphabet_lift` proves the same code valid
  over any larger ordinal alphabet; `gh_wide_code_read_iff` identifies the exact
  truth independent of choice of alphabet. `gh_wide_family_alphabet` uses
  native collection and ordinal bounds to place all members of any ordinal-indexed
  internal family in one alphabet, without a common bound hypothesis.
  `gh_wide_native_join` and `gh_wide_native_union` construct actual codes
  for ordinal-indexed unions, with singleton negation supported by a marked
  new root.

The follow-up module `GHWoodinWideAbsolute` proves literal code validity
and exact common-real truth absolute for full ordinal inner embeddings.
`gh_wide_wf_up` uses an actual native ordinal rank and the least rank in any
outer subset, so no outer power-set agreement or common-real assumption is
needed for validity. The graft family shape transfer and HOD local quotient
joins remain; the all-real truth of an inner join must still be obtained
from the same actual syntax in the ambient model. This packet alone
does not prove the local quotient complete in HOD, genericity, the ultrapower
projection argument, strong infinity-Borel closure, scales, reverse derived
model representation, or Steel–Trang reflection.
