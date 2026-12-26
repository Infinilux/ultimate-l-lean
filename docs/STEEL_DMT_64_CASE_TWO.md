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

## Footnote 15: why the outer measure is real-complete over the inner model

`real_complete_over_wadge_model` proves the relative completeness used on p.35 of [Steel, *The Derived Model Theorem*](https://math.berkeley.edu/~steel/papers/dm.pdf#page=35). The inner ZF model N has Baire reals R, its own Theta, AD and the Martin–Monk minimum property for the strict Wadge order. It embeds with exact sets of members into an outer ZF model. If U is a kappa-complete ultrafilter in the outer model and inner Theta < kappa, then for any actual inner family x ↦ A_x of U-large sets indexed by those reals, the exact intersection of the A_x belongs to U. **Neither** a well-order of R, a choice of reductions for the whole list, U being an element of N, nor real-completeness is assumed. The ranked version uses the actual Wadge ranking of N instead of rebuilding it from semilinearity and well-foundedness.

1. Transpose the given inner family to sections B_i = {x : i belongs to A_x}. An ordinal list of distinct sets all continuously reducible to one fixed set has order type below the inner Theta: a real code for a continuous map selects its preimage, hence its index if present; codes not in the list receive one default index. Ordinal collapse and this actual surjection both live in N.
2. An outer measure-one set of indices has constant inner Wadge rank, since ranks lie below the inner Theta. At that rank select the first occurrence of each distinct section. All these sections reduce to a set of the next higher rank, so the first occurrences have order type below Theta. The canonical within-rank labels therefore concentrate on a second measure-one set; on the intersection the actual sections are equal.
3. Every A_x meets that measure-one set, so the constant section contains every true x. This proves real-completeness for the specified inner families. The argument does not claim real-completeness over arbitrary outer families, find the measurable in the gap, or identify the comparison sharp. Martin–Monk Wadge well-foundedness, or an internal rank map, is an explicit pointclass input, not silently derived here from AD alone.

## One set of real-parameter indiscernibles for a genuine set-stage (no well-order of R)

`measurable_real_stage_types` formalizes the finite-type construction in Steel's footnote 15 in separate models. Assume an outer model of ZF + DC with an actual measurable kappa above the Theta of the inner ZF model. The inner model has AD and Martin–Monk Wadge minima (alternatively use the exact native Wadge ranking). Fix **any actual inner coded set structure** (c,X) and a distinguished fill value u. The result constructs a normal measure and one measure-one H enumerated increasingly in order type kappa. All its increasing tuples of the same internal finite length have the same native type for **every** internal formula and every internal finite tuple of genuine Baire real parameters simultaneously. Every outer finite tuple used in the conclusion is identified with its actual inner tuple. No well-order of R, chart, diagram, candidate H, or sequence of homogeneous sets is assumed.

The proof is deliberately different from selecting a homogeneous set for each real and intersecting: that real-indexed selection need not belong to the inner model. Here the ordinal words themselves are wellorderable in ZF. The complete type of each word is a single actual inner set of reals: formulas and arity headers have a countable numbering in ZF and the actual finite real tuple is packed into another real. Its Wadge rank and its canonical within-rank first-occurrence number form a pair below inner Theta, uniformly for all words. In the outer model this is a small set of colors; a single normal-measure homogeneity table handles every internal arity. Types are read back on the original set structure with the original real parameters.

This endpoint is set-stage indiscernibility, not a club class of indiscernibles for the full L(C,R). It does not assert that one can choose the measurable in the required Theta gap from AD alone, that all real sets are captured at a particular stage in the AD comparison model, or that the diagram is recognized as the correct sharp in Hom*. Those further steps cannot be inferred merely by reinterpreting the previous ZFC cardinal bound.

### All ordinal stretches in the ZFC comparison ground

`measured_named_stretches` constructs a single marked blueprint and the same
real-coded table bounding the sets of reals of the full $L(C,\mathbb R)$.
For **every** ordinal length, its literal term equality is a setoid,
membership descends to its quotient, and there is an ordinal ranking of all
membership edges. The chart is not chosen again for different lengths.
`measurable_bounds_baire` derives the real-carrier size bound from the
actual measurable in the *ZFC* comparison universe: $\mathbb R,\omega\in
V_\kappa$ and a common earlier rank bounds both. This is not an appeal to
choice in the AD model. For the separate AD argument, see
[Larson, §3.4, Theorem 3.18](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=10)
on cofinal strong partition cardinals below its own $\Theta$.

The arbitrary-length result is the literal `Cr_long_d` invariant, not an
identification of the EM collapses with the full marked constructible class,
nor certification that this particular diagram belongs to the ground Hom
pointclass. Those further steps of Steel's sharp argument remain separate.

### Footnote 15: whole-source elementary ultrapower

`whole_marked_trace_embedding` constructs the actual function ultrapower and
the elementary constant embedding of the entire input $N=L(C,\mathbb R)$
(only functions belonging to $N$ are representatives). The outer
nonprincipal complete measure on $\kappa>\Theta^N$ need not be in $N$.
The target satisfies ZF. For each original set of reals $A$, the elements
of $j(A)$ are exactly the $j(x)$, $x\in A$; this applies simultaneously to
$C$ and to all of $\mathbb R$. The identity seed lies in $j(\kappa)$ but is
not $j(i)$ for any $i<\kappa$. Thus this is not the identity embedding.

The key to Łoś without inner choice is the *inner* fibre of a fixed
Scott row: its image contains the outer measure-one set supplied by
rank stabilization. On this fibre choose one real and then the least
ordinal presenting a witness. The resulting selector is an actual
member of $N$, not an outside sequence. Hypotheses state inner AD and
Wadge minima and the actual high outer measure. This is a single **raw**
ultrapower, not yet an identification of its transitive collapse with
the source class, an iterable $♯$, or closure of Hom under sharps.

The predicate-ultrapower quotient and formula manipulations use pinned
YesMetaZFC's NormalUltrapowerExternal (Apache-2.0; see the bundled
YesMetaZFC notices). The choice-free witness construction is adapted
from this repository's GHAlmostChoice/GHAlmostLos for an outer trace.

### Genuine full marked-class self-embedding

`measured_marked_self_embedding` improves the raw ultrapower endpoint:
the actual original $N=L(C,\mathbb R)$ has a **nontrivial elementary map
to itself**, fixing $C$, the real carrier, each individual real and the
whole transitive seed pointwise. Its graph is the particular formula
`TraceShift` with the original measure as an **outer** parameter.
The identity seed witnesses nontriviality. This uses no choice in $N$;
outer DC, countable completeness, inner Wadge minima and the indicated
high outer measure are explicit. The full-map presentation has the defining
range $L(C,\mathbb R)$ of the original model, not an assumed identification
of an ultrapower.

1. Restrict the outer membership relation on each function window to
   genuine inner functions. Outer DC and completeness prove internal
   well-foundedness. Use Mostowski recursion in the outer universe.
2. To place a predecessor back into a smaller transitive window, splice
   the two original functions on an actual **inner** truth fibre. Its
   image is large; the spliced function remains in the original model.
   Outer foundation then proves all local collapses compatible.
3. The collapse range is transitive and contains **all** outer ordinals
   (a least shifted-down ordinal would give a smaller one). Real-coded
   charts prove the generators are fixed. Absoluteness of relative Jensen
   levels gives both inclusions: the range is exactly $L(C,\mathbb R)$.

This establishes the self-embedding part of Steel's p. 35 footnote 15
in the marked, non-wellorderable setting. To finish Claim 1 in Steel's
**indiscernible-type** formulation, its specific real-coded sharp still
needs identification and transfer to Hom. A single elementary embedding
is not recorded here as a proved proper-class iteration or as membership
of its diagram in Hom. For the unrelativized analogue and its additional
iteration argument, see Kunen's theorem in Jech, *Set Theory*, Thm. 18.20.

## Native ZF at the actual marked critical stage

`measured_marked_critical_embedding` strengthens the same elementary
self-map of the whole original inner model: its critical point is exactly κ.
For each α<κ an outer measure-positive fibre gives a native definable fibre;
all members of the collapsed constant α are constants. Internal outer
foundation applied to the definable shift then fixes every such ordinal.
The nonconstant identity class below jκ forces κ<jκ.

`measured_marked_native_stage` constructs *the actual*
`Vκ^N` and `Jκ(TC({C,ℝ}))^N` and proves that both model ZF. For the
second it also obtains the exact ordinal cut κ and its own recognition of the
same relative constructible universe. The proof does not import ZFC into
N, use a well-order of its reals, require that the outer measure belongs to
N, or transfer an outer rank powerset to N. The native rank history and the
outer-definable graph first show that j fixes all of native Vκ pointwise.
Given a relation F in N total on D∈Vκ with output in Vκ, the single set
Vκ∈j(Vκ) bounds the lifted witnesses for j(F) on the unchanged D;
elementarity brings a witness bound back inside Vκ. This proves all the
native collection instances rather than postulating replacement in a chart.

This supplies the good original set stage for the marked-indiscernible
construction of the Case 2 sharp. It is not a proof of class iterability,
closure of Hom* under marked sharps, or the reflection theorem.

## Choice-free capture below the actual inner Θ

In the original N=L(C,ℝ), for every actual A⊆ℝ of N,
`native_real_captured_below_theta` produces α<Θ and A∈Jα(TC({C,ℝ})).
The proof takes an elementary hull surjected by ℝ containing the transitive
seed, the seed as a named point, and A; its collapse fixes those points.
The bounded relative-hierarchy certificate descends to the collapse, and
its ordinal index cannot reach Θ because the entire transitive collapse is
an internal image of ℝ. No choice, AD, regularity of Θ, well-ordering
of ℝ, measurable in N, or bound on the external size of ℝ enters this
argument. In particular the native ZF Jensen stage at the actual critical
point above Θ contains every original real set. This is stage coverage
for the marked-sharp construction, not an assertion that the sharp is Hom*.

## A single full marked blueprint at the native stage

`measured_marked_native_blueprint` on the ZF+DC comparison side
joins the previous two constructions without requiring any new diagram
as a hypothesis. It returns the actual original ZF Jensen stage at κ
containing every native subset of ℝ, an outer normal measure and an
increasing κ-enumeration of a positive H, and the actual satisfaction
blueprint on all coded tasks for that one H. The diagram uses all
internally finite lists of native real parameters and C as the
distinguished default coordinate. Full membership and finite-function
pullback give genuine indiscernibility in the comparison universe, not
just comparison of an externally chosen list of queries. The result
does not assert that H belongs to the inner model. Indiscernibility in
one set structure does not by itself certify the proper-class sharp
or give Hom* membership.

## All ordinal stretches of one genuinely marked diagram

`measured_marked_native_stretches` returns **one** blueprint on the
original, real-set-complete Jensen stage at κ, naming every real, C,
and the object ℝ. For every ordinal α in the comparison universe its
α-length standard term system has a coherent equality/membership quotient
and an actual ordinal-valued strictly descending rank for membership.
The proof does not assume correct quotients, ranks, homogeneity, a
real well-order, a source sharp, or a measure in the inner universe.

* For an internally real-surjected name space B, finite lists of names
  lift along the chart in ZF, even at nonstandard finite lengths. A lifted
  query and a code with singleton support decide exactly the original
  marked task. Thus the native real-parameter homogeneity argument now
  covers B=ℝ∪{C,ℝ}; the distinction between a constant and a name list
  is not suppressed.
* For a purported descending chain of finite-support terms of arbitrary
  ordinal length, each ordinal used is addressed by a pair of natural
  numbers (chain index, position in the finite word). Least addresses
  give an injection of the whole support into ω in ZF. An order copy of
  this countable support fits into the same κ-long homogeneous set.
  Dependent choice in the comparison universe suffices for the
  ill-foundedness test; evaluation in the transitive stage contradicts a
  descending chain there. No choice of countably many arbitrary
  enumerations and no well-ordering of the name space is needed.

This is the all-ordinal-length part of a marked EM sharp in the AD-side
ground. It does not identify a proper-class stretch with all of L(C,ℝ),
prove the required stabilization of old values under end extensions, or
establish generic absoluteness / Hom* membership.

## Exact ordinal cut in the measured chart

`measured_limit_ordinal_cut` proves an equality, not just support lowering. Fix the actual normal-measure-positive sequence enumerated by g, retaining every base constant. At every limit β below κ, the ordinals of the full term hull below g(β) are exactly the ordinals below κ evaluated by terms using only g[β]. For the reverse inclusion choose a fresh measured mark above the old value and g(β); moving the last coordinate back to g(β), while keeping all supports and named parameters fixed, preserves the membership atom. The forward inclusion uses the pinned regressive-tail theorem `bp_sh30_l`. No well-order of the real names is required.

This is an exact cut in the measured chart, not yet a class club of indiscernibles for L(C,ℝ), an identification with C♯, or a proof of C♯ ∈ Hom*. The next passage must transport predecessor bounds through all ordinal stretches and establish the full transitive class collapse.

### Steel 6.4 Case 2, Claim 1: all literal finite-type slices descend

For each internal natural number (n) (not only each metatheoretic numeral), `measured_type_slice_native` produces one (V_n) of the original model whose image is exactly the entire arity-(n) part of the given marked blueprint. This holds for all formula codes and every finite list of names in the same original name space. The increasing finite prefix of the outer indiscernibles pulls back as a function into the common ordinal, even when the indiscernible sequence itself is not native. Truth of the common set structure transfers for that prefix by finite-formula evaluation. The proof does not assume elementary inclusion, native existence of the whole diagram, well-orderability of the real names, external standardness of omega, or closure under sequences of native sets.

`measured_real_query_slice` proves the same conclusion for the preimage of the slice along any single native relation coding queries by reals, with both directions of membership for the actual outer blueprint. This proves the finite-type descent step of Claim 1, not that the externally assembled code is already in Hom*, nor its full-class sharp authentication. A separate countable clopen Wadge assembly is needed.

### Claim 1: a single real code for the entire marked blueprint is Wadge-below the higher generator

For a marked set-stage blueprint as above in the comparison universe, `native_marked_blueprint_in_hom` constructs one real set `Y` in the Wadge-initial pointclass containing the higher generator `D`. The real reader is constructed in the original model without using the blueprint: a digit labels the formula/arity header, and the remaining real codes a finite list of names through the real-surjected native name space. Every legitimate outer task has a code isolating exactly that task, and membership of the corresponding tagged query in `Y` agrees in both directions with membership in the *same actual* blueprint. This works at every internal finite arity and for all named parameters, not just an externally enumerated fragment.

For any fixed native coding relation, `measured_diagram_below_generator` descends all arity slices, builds their sequence in the outer model, and constructs a single continuous reduction to `D`. Only countable choice for reals is used for the reduction: select real codes for the closed graphs of the reductions, recover each graph uniquely, and paste by first digit. The proof does not assume that the sequence of slices or reductions belongs to the inner model, any global well-order of the reals, or general sharp closure of Hom*.

The input pointclass is required to contain `D` and be downward closed for actual positive Wadge reductions; `D` must dominate the real sets of the native model. These are the generator properties, not an assumption of the conclusion. This establishes the Hom* capture of this measured marked **set-stage** EM diagram. Identifying it with the full proper-class `L(C,R)` sharp in Steel's subsequent argument, and generic absoluteness of that sharp, are further obligations. No complete Case 2 or reflection theorem is claimed.

## The exact old-ordinal cut in *all* stretches

`sharp_stretch_morphism` sends the actual equality quotient for any nonzero ordinal length into that for any order-embedded length, injectively and with two-way membership. The action on terms respects identities and composition; neither formulas nor named reals are relabelled. `sharp_stretch_cut_is_old` proves a stronger property of the critical limit marks: if a term of the stretch to any ordinal α is a member of the generator for a limit β∈α, it is equal in the same blueprint to the image of a term of the literal β-stretch. There is no hypothesis postulating a compatible chart or a support bound.

To see why no unfilled interval is silently assumed, place the finitely many old labels below β at the **consecutive first** measured marks, place β at the ω-th measured mark and the remaining old labels after it. Source SH30 gives an equal term supported strictly below this ω-th mark. Every new label of its finite support lies after the consecutive head; fit these finitely many labels in increasing order after the old head and below β. Both placement maps are constructed even in an ambient model whose ω is not externally standard. This stabilizes all ordinal predecessors below the limit generators; it is not yet a full-class Mostowski collapse, a proof of the remaining generic absoluteness, or closure of Case 2.
