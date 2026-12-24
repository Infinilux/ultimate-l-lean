# New-derived-model section recovery (item 3)

Steel–Trang, [AD+, Derived Models and Sigma1-reflection, pp. 2, 4–5](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=4),
uses the actual new derived-model representation, the real-surjective
transitive-hull lemma, and Zhu's 2010 lecture notes Lemma 7. The conference
page links the older NUS host, which is currently inaccessible. The archive
lookup did not obtain the lecture. We do not claim to reproduce the missing
lemma's exact statement or proof. Steel DMT 6.8 is only the old-model
lowering theorem, not a new-to-old bridge.

This step constructs an actual stage name of the real section of an
arbitrary formula interpreted in the full product collapse. Its parameters
may include the canonical full symmetric-real set and any real or ground
set given by frozen-prefix names. In particular the formula can describe
membership in a new-derived-model witness defined using the full symmetric
real set, rather than a set already known to be homogeneous.

`gh_new_stage_section` uses the actual bounded pool of nice real names.
The native forcing schema selects (name, prefix condition) exactly when
the latter forces the full-product formula. The full formula can always
be reduced to a prefix condition by the established tail homogeneity for
the canonical real name. Evaluating the new name in the actual prefix
generic and taking the intersection with the prefix real set yields an
inner object. Its image in the actual full extension is exactly the
restriction of the given formula to the very same prefix reals, not just
a pointwise definability assertion. No Hom membership, witness reflection
or new=old premise is used.

The strengthened construction now gives **one fixed stage name**
independent of the full generic. Its graph is determined in the ground by
the explicit forcing formula and the stage-real name. 
`gh_new_stage_name_graph_image` transports this entire defining equation
under elementary embeddings, for all target names and conditions, not only old
ones. `gh_new_stage_section_read_graph` then evaluates the transported graph
in any target product generic satisfying the stated name/support facts.
This supplies actual term transport on the new-model side, without assuming
its predicate belongs to the old Hom pointclass.

The next essential obligation is to obtain a code whose stage restrictions
also give the relevant HC witness truth and commute with the cofinal
stationary-tower or equivalent embeddings. Mere recovery of all
sections in their corresponding stages does **not** prove HC elementarity
or inclusion in the image of Hom. Neither follows merely from the two
models sharing reals. The C-scales or all-set-Suslin conclusions in
Larson–Sargsyan–Wilson require additional cofinal strong cardinals, and
are not used.

Strict Lean 4.36.0 endpoint, standard metatheoretic axioms only.
