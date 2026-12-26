import UBScaleGhTraceComplete
import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Literal compatibility: the recoded finite first coordinate is
a subfunction of the fixed real. -/
set_predicate SuslinCompatible / suslinCompatible_m (d s x) in M using I :=
  ⟪∃ v, Fseq_recode_d(d,s,v) ∧ v ⊆ x⟫

set_predicate SuslinSection / suslinSection_m (d T x S) in M using Z, Z.1, I :=
  ⟪∀ s, s ∈ S ↔ s ∈ T ∧ SuslinCompatible(d,s,x)⟫

include Z in
theorem suslin_section_exists {w Y F T R d x : M.Domain}
    (hw : M.IsOmega w) (left : Tp_left_d I Y w d)
    (space : Fseq_space_d I w Y F) (reals : Fseq_space_d I w w R)
    (tree : Tree_d F T) (fx : M.IsSetFunctionFromTo I x w w) :
    ∃ S, SuslinSection Z d T x S ∧ Tree_d F S ∧
      ∀ q, M.IsSetFunctionFromTo I q w Y →
        (Branch_d F S q ↔ Branch_d F T q ∧ M.IsLeftFunctionProjection I x q w w) := by
  obtain ⟨U,cut⟩ := hg_section_exists_l Z R x
  have tU := hg_section_tree_l cut
  obtain ⟨S,filter⟩ := tp_filter_l I Z d F T U
  have ts := filter.tree_l I Z left space reals tree tU
  have eq S' (filt : Tp_filter_d I d F T U S') : SuslinSection Z d T x S' := by
    obtain ⟨P,pull,inter⟩ := filt
    intro s
    refine (inter s).trans (and_congr_right fun st => ?_)
    constructor
    · intro sp
      obtain ⟨sf,v,vu,rc⟩ := (pull s).mp sp
      exact ⟨v,rc,((cut v).mp vu).2⟩
    · rintro ⟨v,rc,vx⟩
      obtain ⟨n,nw,sfn⟩ := (space s).mp (tree.1 s st)
      have vfn := rc.function_l I Z left.1 sfn
      exact (pull s).mpr ⟨tree.1 s st,v,(cut v).mpr ⟨(reals v).mpr ⟨n,nw,vfn⟩,vx⟩,rc⟩
  refine ⟨S,eq S filter,ts,fun q fq=>?_⟩
  obtain ⟨y,fy,rec⟩ := ZF.fseq_compose_l I Z left.1 fq
  have proj := (left.projection_l I Z fq).mp rec
  refine (filter.branch_l I Z hw left space reals fq proj).trans (and_congr_right fun qt=> ?_)
  refine (hg_section_branch_l Z hw reals cut fx fy).trans ?_
  constructor
  · rintro rfl
    exact proj
  · intro p
    exact (fn0_of_function_l K fy).ext_l Z.1 (fn0_of_function_l K fx) (fun i iw=>by
      obtain ⟨a,_,ia⟩ := fy.2.2 i iw
      exact ⟨a,ia,(p.2 i a).mpr ((proj.2 i a).mp ia)⟩)

/-- For every nonprojecting real one may use a rank bounded by one
ACTUAL ordinal chosen from the model. No external wellfoundedness or
uniform selection of ranks is needed. -/
set_predicate SuslinUniformWitness / suslinUniformWitness_m (w Y d T x h) in M using Z, Z.1, K, I :=
  ⟪KP.ord0_sat_l(h) ∧ ∃ S G, SuslinSection(d,T,x,S) ∧ cg_rank0_sat_l(w,Y,S,h,G)⟫

include Z in
theorem suslin_uniform_section_rank {w A Y F T R d V : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (real : Baire_d I w A)
    (left : Tp_left_d I Y w d) (space : Fseq_space_d I w Y F)
    (reals : Fseq_space_d I w w R) (tree : Tree_d F T)
    (read : ∀ x, M.mem x V ↔ M.mem x A ∧ ¬ Tp_projection_d I w w Y F T x) :
    ∃ Θ, M.IsOrdinal Θ ∧
      ∀ x, M.mem x V → ∃ h S G, M.mem h Θ ∧ SuslinSection Z d T x S ∧ Cg_rank_d w Y S h G := by
  have total x (xV : M.mem x V) : ∃ h, SuslinUniformWitness Z w Y d T x h := by
    obtain ⟨xr,no⟩ := (read x).mp xV
    have fx := (real.2 x).mp xr
    obtain ⟨S,sc,ts,br⟩ := suslin_section_exists Z hw left space reals tree fx
    obtain ⟨h,G,rk⟩ := tree_rank_l Z hw dc space ts (fun q fq hb =>
      no ⟨q,fq,(br q fq).mp hb |>.1,(br q fq).mp hb |>.2⟩)
    exact ⟨h,rk.ordinal,S,G,sc,rk⟩
  let φ : BinarySchema 4 := ⟨closedₛ suslinUniformWitness_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[T,d,Y,w].get i,fun _=>w⟩
  have sat x h : φ.denote ρ x h ↔ SuslinUniformWitness Z w Y d T x h := by
    exact suslinUniformWitness_sat_l Z ((ρ.push x).push h) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨U,coll⟩ := ZF.collection_exists_d Z φ ρ V (fun x xv=>(total x xv).imp fun h hh=>(sat x h).mpr hh)
  obtain ⟨W,tr,uw⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) U
  obtain ⟨Θ,oΘ,part⟩ := KP.ordinal_part_l K tr
  refine ⟨Θ,oΘ,fun x xv=>?_⟩
  obtain ⟨h,hu,hh⟩ := coll x xv
  obtain ⟨oh,S,G,sec,rk⟩ := (sat x h).mp hh
  exact ⟨h,S,G,(part h).mpr ⟨tr U uw h hu,oh⟩,sec,rk⟩

#print axioms suslin_section_exists
#print axioms suslin_uniform_section_rank
end UltimateL.HODSeat.UBScaleSource
