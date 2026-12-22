import UltimateL_SteelHomogeneous
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementTree

/-!
# Adapter from Steel's one-point measure system to coherent RQ chains

`Represents` stores one measure on a fixed support for each finite-node
label, together with a projection map between measures at adjacent nodes.
The RQ construction uses finite-dimensional measures and prefix projections.
This file makes the first, exact extraction explicit: it selects the
measure attached to every label, packages the whole family as one coded
graph, and extracts every coherent chain. It does not yet identify these
one-point measures with the finite-dimensional pushforwards required by RQ.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- External indices for the nodes of an internal set `w`. -/
abbrev NodeIndex (w : M.Domain) := {n : M.Domain // M.mem n w}

/-- Choose the unique measure assigned by the representation graph to a
node. The internal graph remains the authoritative code. -/
noncomputable def chosenMeasure {w S G : M.Domain}
    (fg : Fn0_d (M := M) w S G) (n : NodeIndex (M := M) w) : M.Domain :=
  Classical.choose (fg.2.1 n.1 n.2)

theorem chosenMeasure_edge {w S G : M.Domain}
    (fg : Fn0_d (M := M) w S G) (n : NodeIndex (M := M) w) :
    Rd_entry_d (M := M) n.1 (chosenMeasure fg n) G :=
  (Classical.choose_spec (fg.2.1 n.1 n.2)).2

/-- The complete one-point data carried by a Steel representation. -/
structure RQNodeData (w R A T : M.Domain) where
  X : M.Domain
  Q : M.Domain
  p : M.Domain
  S : M.Domain
  G : M.Domain
  labels : Labels (M := M) w Q
  projection : Fn0_d (M := M) X X p
  measures : NodeIndex (M := M) w → M.Domain
  measureGraph : Fn0_d (M := M) w S G
  measureRows : ∀ n, Rd_entry_d (M := M) n.1 (measures n) G
  good : ∀ n, FilterZF.Maximal_d (ℳ := M) X (measures n) ∧
    CompleteOn (M := M) T (measures n)
  projects : ∀ x, M.mem x R → ∀ n m,
    Step (M := M) Q x n.1 m.1 →
      Projects (M := M) (measures n) (measures m) p
  test : ∀ x, M.mem x R →
    (M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x)

/-- Extract the RQ-facing one-point system from `Represents`, without
strengthening any of its hypotheses. -/
noncomputable def Represents.toRQNodeData {w R A T : M.Domain}
    (rep : Represents (M := M) w R A T) : RQNodeData (M := M) w R A T :=
  let X := Classical.choose rep
  let hX := Classical.choose_spec rep
  let Q := Classical.choose hX
  let hQ := Classical.choose_spec hX
  let p := Classical.choose hQ
  let hp := Classical.choose_spec hQ
  let S := Classical.choose hp
  let hS := Classical.choose_spec hp
  let G := Classical.choose hS
  let hG := Classical.choose_spec hS
  let labels := hG.1
  let fp := hG.2.1
  let fg := hG.2.2.1
  let good := hG.2.2.2.1
  let proj := hG.2.2.2.2.1
  let test := hG.2.2.2.2.2
  let ν : NodeIndex (M := M) w → M.Domain := chosenMeasure fg
  ⟨X, Q, p, S, G, labels, fp, ν, fg,
    (fun n => chosenMeasure_edge fg n),
    (fun n => good n.1 (ν n) (chosenMeasure_edge fg n)),
    (fun x hx n m hstep =>
      proj x hx n.1 m.1 (ν n) (ν m)
        (chosenMeasure_edge fg n) (chosenMeasure_edge fg m) hstep),
    test⟩

/-- The selected measure family is still represented by the original
single internal graph, not by an external family of unrelated choices. -/
theorem RQNodeData.measure_code {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T) :
    Coded (M := M) w (fun n : NodeIndex (M := M) w => n.1) d.measures :=
  ⟨d.S,d.G,d.measureGraph,d.measureRows⟩

section Pushforward

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The project's `CompleteOn` hypothesis gives the exact internal
intersection required by `Ed_complete_d`: first choose a measure-one lower
bound, then use upward closure to put the definable intersection itself in
the ultrafilter. -/
theorem CompleteOn.toEdComplete {κ X U : M.Domain}
    (oκ : M.IsOrdinal κ) (complete : CompleteOn (M := M) κ U)
    (filter : FilterZF.IsFilter_d (ℳ := M) X U) :
    Ed_complete_d κ X U := by
  intro μ hμ F hF
  have closed : CompleteOn (M := M) μ U :=
    complete.restrict Z (oκ.transitive.memberSubset hμ) filter.2.1
  obtain ⟨B,hB,sub⟩ := closed F hF
  obtainₛ R, read := ⟪x ∈ X | Ed_all_d(μ, U, F, x)⟫ using I
  have br : M.MemberSubset B R := by
    intro x hx
    apply (read x).mpr
    refine ⟨filter.1 B hB x hx,?_⟩
    intro i hi Y hY edge
    exact sub i Y edge x hx
  have rsub : M.MemberSubset R X := fun x hx => (read x).mp hx |>.1
  exact ⟨R,filter.2.2.1 B R hB br rsub,read⟩

/-- Pushforward preserves both maximality and the arbitrary completeness
fragment supplied by `Represents`. This is the key closure fact needed to
turn the one-point measures into finite-dimensional RQ measures. -/
theorem RQNodeData.pushforward_complete {w R A κ Y f : M.Domain}
    (oκ : M.IsOrdinal κ)
    (d : RQNodeData (M := M) w R A κ)
    (n : NodeIndex (M := M) w)
    (map : Fn0_d (M := M) d.X Y f) :
    ∃ V, Ed_push_d d.X Y (d.measures n) f V ∧
      FilterZF.Maximal_d (ℳ := M) Y V ∧
      Ed_complete_d κ Y V := by
  have maximal := (d.good n).1
  have complete' := CompleteOn.toEdComplete (M := M) Z oκ (d.good n).2 maximal.1
  obtain ⟨V,push,maximalV⟩ := ed_push_measure_l Z maximal map
  exact ⟨V,push,maximalV,
    ed_push_complete_l Z maximal.1 map push complete'⟩

end Pushforward

section RQPool

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A finite-dimensional orbit pool is a family of measures on word spaces,
each obtained by pushing forward one of the representation's one-point
measures. The still-missing construction is to build this pool from the
finite orbit maps of the projection function. -/
structure RQOrbitPoolData {w R A κ ω P U_t : M.Domain}
    (d : RQNodeData (M := M) w R A κ) : Prop where
  row : ∀ U, M.mem U U_t →
    ∃ label : NodeIndex (M := M) w, ∃ n X f,
      M.mem n ω ∧ Rq_words_d n P X ∧
      Fn0_d (M := M) d.X X f ∧
      Ed_push_d d.X X (d.measures label) f U

/-- Once the finite orbit maps and their pushforwards have been collected,
`Represents`' arbitrary completeness supplies exactly the generic RQ
complete-pool hypothesis. -/
theorem RQOrbitPoolData.toCompletePool
    {w R A κ ω P U_t : M.Domain}
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    (pool : RQOrbitPoolData (M := M)
      (ω := ω) (P := P) (U_t := U_t) d) :
    Rq_complete_pool_d ω P κ U_t := by
  intro U hU
  obtain ⟨label,n,X,f,nω,words,map,push⟩ := pool.row U hU
  obtain ⟨V,push',maximal,complete⟩ :=
    RQNodeData.pushforward_complete (M := M) Z oκ d label map
  have eq : U = V := Z.1.eq_of_same_members U V fun B =>
    (push B).trans (push' B).symm
  subst U
  exact ⟨n,X,nω,words,maximal,complete⟩

/-- Feed the extracted complete pool into the library's canonical quotient
charts and bad-candidate-label construction. This is the RQ descent-to-label
step; the remaining GroundSound work is to build `RQOrbitPoolData` and prove
that non-membership in `A` rules out a measured projection. -/
theorem RQOrbitPoolData.toBadCandidateLabels
    {w R A κ ω P U_t W τ Y H θ Q T x : M.Domain}
    (CM : M.Models ZFC)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω)
    (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω)
    (size : M.CardinalLessOrEqual I W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct I Y U_t P)
    (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual I θ H)
    (wκ : M.mem ω κ)
    (pool : RQOrbitPoolData (M := M)
      (ω := ω) (P := P) (U_t := U_t) d)
    (no : ¬ Td_measured_projection_d ω P Q T U_t x) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z ω P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' := by
  have completePool := RQOrbitPoolData.toCompletePool (M := M) Z d oκ pool
  have measurePool : Rq_measure_pool_d ω P U_t :=
    completePool.countably_complete_l wκ
  obtain ⟨C,J,charts⟩ := rq_pool_quotients_l Z CM hw oθ ne measurePool
  obtain ⟨K₀,S,A',nodes,labels⟩ := rq_bad_candidate_labels_l Z CM hw
    small power size oκ τκ completePool pair space oθ bound charts no
  exact ⟨C,J,K₀,S,A',charts,nodes,labels⟩

end RQPool

/-- The labels form a cover of `w` when indexed by their own subtype. -/
theorem nodeIndex_cover {w : M.Domain} :
    Covers (M := M) w (fun n : NodeIndex (M := M) w => n.1) := by
  intro x hx
  exact ⟨⟨x,hx⟩,rfl⟩

/-- A represented rejection test is exactly an ordinal-valued descent on
all labelled finite extensions. This is the direct bridge to the RQ
bad-tower criterion. -/
theorem RQNodeData.badBranch_iff_descent {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) :
    BadBranch (M := M) w d.X d.Q d.p d.G x ↔
      Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) := by
  exact branch_iff (nodeIndex_cover (M := M) (w := w))
    d.measureGraph d.measureRows

/-- For every real in the represented set, there is no global ordinal
descent through the labelled finite-extension system. -/
theorem RQNodeData.mem_iff_no_descent {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R) :
    M.mem x A ↔
      ¬ Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) :=
  (d.test x hx).trans (not_congr (d.badBranch_iff_descent (x := x)))

/-- For every real outside the represented set, the representation
provides a global ordinal descent certificate. -/
theorem RQNodeData.descent_of_not_mem {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (notMem : ¬ M.mem x A) :
    Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p) := by
  apply Classical.byContradiction
  intro noDescent
  exact notMem ((d.mem_iff_no_descent hx).mpr noDescent)

/-- Along any external infinite chain of successive finite extensions,
the represented measures form a coherent one-point measure tower. -/
theorem RQNodeData.chain_data {w R A T x : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (chain : Nat → NodeIndex (M := M) w)
    (step : ∀ k, Step (M := M) d.Q x
      (chain k).1 (chain (k + 1)).1) :
    ∃ μ : Nat → M.Domain, ∀ k,
      Rd_entry_d (M := M) (chain k).1 (μ k) d.G ∧
      FilterZF.Maximal_d (ℳ := M) d.X (μ k) ∧
      CompleteOn (M := M) T (μ k) ∧
      Projects (M := M) (μ k) (μ (k + 1)) d.p := by
  let μ : Nat → M.Domain := fun k => d.measures (chain k)
  refine ⟨μ,?_⟩
  intro k
  exact ⟨d.measureRows (chain k), (d.good (chain k)).1,
    (d.good (chain k)).2,
    d.projects x hx (chain k) (chain (k + 1)) (step k)⟩

/-- Compose two successive projection relations. If `q` sends the last
measure to the middle one and `p` sends the middle one to the first, the
composite graph sends the last measure directly to the first. -/
theorem Projects.comp (Z : M.Models ZF) {X ν ρ σ p q : M.Domain}
    (qfn : Fn0_d (M := M) X X q) (pfn : Fn0_d (M := M) X X p)
    (first : Projects (M := M) ν ρ p)
    (second : Projects (M := M) ρ σ q) :
    ∃ r, Fn0_d (M := M) X X r ∧ Projects (M := M) ν σ r ∧
      ∀ x y, Rd_entry_d (M := M) x y r ↔
        ∃ z, Rd_entry_d (M := M) x z q ∧ Rd_entry_d (M := M) z y p := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨r,rf,compose⟩ := ZF.exists_compositionFunction Z I
    (fn0_function_l (ZF.modelsKP Z) qfn)
    (fn0_function_l (ZF.modelsKP Z) pfn)
  have comp_iff : ∀ x y, Rd_entry_d (M := M) x y r ↔
      ∃ z, Rd_entry_d (M := M) x z q ∧ Rd_entry_d (M := M) z y p := by
    intro x y
    constructor
    · intro hxy
      exact ((compose x y).mp hxy).2
    · rintro ⟨z, qxz, pzy⟩
      exact (compose x y).mpr ⟨(qfn.bound_l qxz).1, z, qxz, pzy⟩
  refine ⟨r, fn0_of_function_l (ZF.modelsKP Z) rf, ?_, comp_iff⟩
  intro B hB
  obtain ⟨L,hL,firstRead⟩ := first B hB
  obtain ⟨K,hK,secondRead⟩ := second L hL
  refine ⟨K,hK,?_⟩
  intro x hx
  obtain ⟨z,hz,qxz⟩ := secondRead x hx
  obtain ⟨y,hy,pzy⟩ := firstRead z hz
  exact ⟨y,hy,(comp_iff x y).mpr ⟨z,qxz,pzy⟩⟩

end UltimateL.Sealing.Measure
