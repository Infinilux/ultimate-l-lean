# A properly higher generator in Steel 6.4, Case 2

Source: J. R. Steel, *The Derived Model Theorem*, [Berkeley notes](https://math.berkeley.edu/~steel/papers/dm.pdf), pp. 35–36, proof of Lemma 6.4, Case 2, Claim 1.

The choice of D in the first sentence of that proof reverses the two arguments: the printed condition would put C outside L(D,R*), but the next inference C ≤W D puts C inside that model. The condition needed is **D outside L(C,R*)**. This patch proves the pertinent existence and dominance, rather than assuming the reversed statement or relying on a change of wording.

* `SteelCaseTwo.initial_segment_carried`: a self-dual Wadge-downward closed pointclass H, all of whose members belong to a member-full inside model’s powerset of the reals, is itself represented inside. The inside model has its usual Wadge ranking and semilinearity. If every set in that powerset is covered, take the entire powerset; otherwise, take the first omitted inside rank by separation **in the ambient model**, then recover the cut by separation **inside**, with that ordinal as parameter. The outside predicate H is never used in an inside separation. No external wellfoundedness is assumed.
* `SteelCaseTwo.outside_single_seed`: suppose E belongs to L(H,R*) but not to the fixed L(C,R*). If H is complement-closed and downward closed under real-coded Wadge reductions, and the fixed single-generator model has semilinearity and its ordinal ranking, then some D in H lies outside L(C,R*). Otherwise the preceding result places H *as a set* in L(C,R*), hence the entire relative construction including E there.
* `SteelCaseTwo.higher_generator`: when C belongs to H, H admits the Wadge alternative on its own sets, and each L(D,R*) for D in H satisfies AD, the same D can be taken strictly above **every real set of L(C,R*)** in Wadge degree, with C belonging to L(D,R*). This uses comparison in H and then determinacy inside L(D,R*), **not** AD in the ambient collapse extension.

The first-seed internal ordinal Wadge ranking, the Case 2 witness discrepancy, and the stated pointclass closure are explicit inputs. No general scale, sharp, tree production, or witness reflection is assumed. These results give the higher generator needed to bound the finite indiscernible types in Claim 1. They do not construct those indiscernibles, identify the full tower pointclass, prove Lemma 6.4, or complete the Woodin scale theorem.

## Reading a genuine C-named blueprint (Claim 3)

`named_indiscernible_diagram` builds one real-coded finite-type diagram from an actual Skolem system, indiscernibles, and truth blueprint **with C as distinguished parameter and ℝ as a separate real carrier**. All supported real-set terms of that chart have explicit continuous Wadge reductions to this same diagram. The code and its HF-header numbering are in the conclusion, not an unspecified dominating set.

The proof uses the general unpacked query `bp_real_member_query_l` from YesMetaZFC (the library's packed variant specializes the named parameter to ℝ). It encodes the fixed finite syntax/arity header independently of the input. Two actual continuous finite-row maps encode the variable real and constants; injectivity of the numbering and uniqueness of finite Baire-row decoding give the converse direction on the exact produced codes.

This is the finite-term reduction used in the passage from a relative sharp to its real-set Wadge bound. It does **not** assume the Wadge reductions or replace C by a real. Obtaining the right indiscernibles and showing that the term hull covers **all** real subsets of L(C,R*) remain mathematical prerequisites. This is not yet Claim 3 or Lemma 6.4.

## Condensation and the universal real-set bound (Claim 3)

The new endpoint `named_chart_dominates_lcr` covers **every** real subset of the proper class `L(C,ℝ)` in one comparison ground. It produces a single coded diagram Y and proves A ≤_W Y for each such A, not just A already known to be a supported term. Its hypotheses describe the actual C-named elementary term hull of the indicated transitive source: inclusion of all real generators and C, a length-κ increasing sequence of indiscernibles in its range, and extraction of a supported term from an element in that range.

1. If |ℝ| ≤ μ < κ for infinite cardinal μ and cardinal κ in the comparison ground, the literal seed TC({C,ℝ}) has size ≤ μ, even for an arbitrary C ⊆ ℝ. Relative condensation puts every real subset of L(C,ℝ) in Jκ(TC({C,ℝ})).
2. In the elementary collapse, fixing all reals and having C in its range implies that it fixes C, ℝ and the exact same transitive seed. The κ-long increasing sequence forces its ordinal height to be exactly κ, so the collapsed domain is Jκ of this seed, and its embedding fixes each of these sets of reals.
3. Apply the already verified finite-term query to that same element in the actual hull. No Wadge reduction, correct height, or coverage of all real sets is added as an assumption.

This condensation is a theorem **about an elementary term-hull chart**. Producing the chart in the required comparison ground for arbitrary C (the library's unparameterized ℝ-sharp construction cannot substitute ℝ for C), and proving that its particular diagram is available in Hom* by sharp closure, are separate obligations. No Θ/continuum comparison across different models, arbitrary measurable above the collapse, tower absoluteness or complete proof of Lemma 6.4 is claimed here.

## Actual elementary term hull for the marked language

`named_em_chart_real_terms` now **constructs** the elementary chart from the actual sequence of indiscernibles and its raw finite truth table on B = ℝ ∪ {C,ℝ}. No elementary submodel, term-hull representation of all sets of reals, or choice function on the reals is assumed. The result extracts a supported term for every real subset of the proper class L(C,ℝ).

* Within the indicated relative Jensen model, every set is ordinal-definable using the transitive seed and a finite tuple from that seed. Given an existential formula with parameters already in the hull, choose the *least ordinal* that permits **some** seed tuple to yield a witness. That ordinal is uniquely definable from the original parameters. The tuple may depend on the existential query; every one of its finitely many coordinates is already available. This proves actual Tarski–Vaught witness closure without requiring the hull to contain all ordinals. Translating model-finite to externally finite lists uses the explicit standard-omega hypothesis.
* Closure under single-valued definable operations plus C and every real suffices: it gives the exact ℝ, the pair {C,ℝ}, and its transitive closure element by element. The source syntax compiler returns a supported term for a uniquely defined object. Realization and collapse are applied to B containing the two named constants, with B itself uniquely defined from those constants. The old unmarked ℝ-sharp theorem is not substituted.
* Still separate: the measure and the correct chart/height must exist in the comparison ground. The finite code with B-coordinates must be read as a set of **reals** using tags for the two extra constants; it cannot simply be plugged into a query encoder for real coordinates only. Steel's printed definition on p35 explicitly mentions real names but not a predicate for C. No identification of the marked diagram with the sharp certified in Hom* is made here.

For the private compiler adapted from the pinned YesMetaZFC helper, provenance and license are recorded in the source and in `third_party/YesMetaZFC`.

## Building the actual marked chart from a measurable

In a single ZFC comparison ground with standard omega, suppose the Baire reals have cardinality at most an infinite cardinal mu strictly below a measurable kappa. For arbitrary C contained in the reals, `measurable_named_chart` now constructs the chart in the literal stage J_kappa(TC({C,R})). The input contains no indiscernible sequence, type diagram, chart, term-covering assumption, or large-cardinal hypothesis beyond the stated measure. The normal-measure construction homogenizes the finite marked types over R union {C,R}; the elementary term hull then supplies a supported term for every set of reals of the full L(C,R).

This is a theorem internal to the specified comparison ground. It does **not** itself supply the measurable there from old-derived-model hypotheses; nor does it show that the raw marked type diagram has a real code belonging to Hom*, or identify that code with the unmarked sharp in the printed theorem. In particular this is not the whole Case 2 reflection proof.

## Single real-coded diagram bounding the full marked hierarchy

In the same ZFC comparison ground as above, `measured_named_sharp_real_code` now constructs one actual set Y of Baire reals from the measured diagram. For **every** set of reals A in the full L(C,R) there exists a continuous reduction A ≤_W Y. Both the exact normalized table (on every row, not just queried rows) and the exact membership test for Y are exposed. No Wadge bound or pre-existing real code is assumed.

The expanded chart names C and R, which need not be Baire reals. A fixed hereditarily finite mask attached to the formula/arity header tells the decoder whether a coordinate is literal data, C, or R. The other coordinates stay genuine Baire reals. Input x always remains a literal real in its first slot, and the mask does not depend on x. The decoded finite graph is unique even if C is itself a real, or C = R. This supplies the continuous read of a supported term without replacing either marked name by an arbitrary real.

This is the Wadge bound for a particular **marked finite-type diagram** in the comparison ground, not yet the statement that this code lies in the correct Hom. Neither the proper-class indiscernibility of this chart nor the uniform sharp recognition or generic absoluteness needed to transport the diagram is asserted. Steel's separate AD + DC_R step in footnote 15 requires real-indexed completeness over L(C,R), not a well-order of the reals of that AD model.
