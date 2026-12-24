# Fixed-test graph: the obstruction to repairing the sliding tiles

This is a proof-direction audit, not a new Lean theorem. It concerns the actual original model N, x, f, g and the literal marked decoder in Remark 4.4. Work in the same hypotheses as the checked sliding construction and hard branch.

## What is already available

- `gh_trace_native_decoder_iff` identifies the fixed test with its actual transitive Jensen decoder, including all real anchors.
- `gh_sliding_fixed_collapse` and `gh_sliding_recode` construct an actual passing graph D and a digit z such that for each n there is Y_n in the old carrier U with D and Y_n agreeing on the clopen set V_n = {c : c(z)=n}. No single old Wadge bound is asserted.
- `gh_sliding_join` joins continuous reductions from these clopen pieces using internal DC. `gh_ready_under_signed_map` closes U under signed continuous reductions.
- `GhSlidingHard` puts every ordinary positive Suslin set in U. `GhSlidingMinimum` says that the original passing E is signed least, E is outside U, and membership in U is exactly the signed Wadge rank cut below ζ. In particular no passing D can be in U.
- The low hereditarily finite frame construction (`gh_hf_fixed_graph_scs`) already works, but the hard branch explicitly excludes such a root frame.

## Why a finite repair of the existing graph cannot suffice

Define the **actual tile** P_n = V_n ∩ D = V_n ∩ Y_n. These sets belong to U by bounded separation over its real core. They form an internal sequence in N from the single D and the digit z; no simultaneous choice of the old Y_n is required.

If B ∈ U is a common positive Wadge upper bound for the tiles P_n, use their reductions on the corresponding V_n in `gh_sliding_join`. Then D reduces to B and belongs to U, contradicting the signed minimum. The same conclusion holds for a common signed bound, by tagging the bound and its complement inside U. Thus the actual tile degrees are cofinal in ζ; a common bound strictly below ζ cannot exist.

In fact infinitely many of these actual tiles must fail to be positive Suslin. Suppose only finitely many do. Take an internal countable tagged union C of all the remaining P_n (using empty sets for the exceptional indices). Each tagged component is positive by continuous preimages and clopen restriction, hence C is positive by ordinary one-sided Suslin countable-union closure (`gh_positive_omega_union` is the checked internal closure theorem). Thus C ∈ U. Tag C together with the finitely many exceptional P_n in one finite disjoint sum B. This is in U by bounded separation on the real core. Every P_n continuously reduces to B via its tag, yielding exactly the forbidden common bound above.

This paper argument uses no general Σ²₁ scale theorem, maximal-Suslin theorem, or witness reflection. It does not establish any new Lean endpoint. It shows why merely assembling finitely many low repairs on the old literal sliding charts cannot give an everywhere-positive code. A successful replacement needs a substantially different chart construction, not another closure wrapper around the existing graft.

## Independent alternatives and remaining gap

- A positive family with any passing section is enough (`gh_passing_family_outside`, `gh_hard_family_tree_absurd`). Conversely its actual section is positive by `gh_pair_section_reduces` and `gh_suslin_of_reduces`: arbitrary families therefore do not make the existence issue easier than finding one positive passing graph.
- The directed collapse fixes every literal real. It also fixes a subset of R contained in the hull, so simply taking a smaller hull containing the original seed does not replace a high seed with a low one.
- The trace-scale trees in `gh_trace_common_ad_scale_cover` are useful in the common larger AD trace model, but do not place an original-model tree in N. Replacing N changes the required old HOD/rank-cut reflection.
- Woodin's [Takagi notes, Theorems 3.49–3.51](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=19) state the broad scale and basis results, without filling the needed proof there. [Chan–Jackson–Trang, *Infinity-Borel Codes in Natural Models of AD⁺*, §§4–5](https://williamchan-math.github.io/papers/infty_borel_codes_natural_models.pdf) has useful relative-HOD machinery, but its Claim 5.1 in the θ₀=Θ case uses the general Σ²₁ scale theorem. Neither supplies here an independently verified low chart or avoids the presently unresolved scale/reflection dependency.

The direct passing-graph lane remains open: construct a genuinely low collection of charts meeting the exact original decoder equations and covering all reals, or construct an independent actual passing positive graph. Neither has been obtained. The separately pursued canonical-family and published scale routes remain viable; this obstruction does not disprove them.
