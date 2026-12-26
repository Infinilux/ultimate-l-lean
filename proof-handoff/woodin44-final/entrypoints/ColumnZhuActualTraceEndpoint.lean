import ColumnZhuActualFixedEndpoint
import UBScaleGhTraceComplete
import PrincipalActualADPlus
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 13000000
set_option maxRecDepth 7000

/-- Literal original trace application. All abstract outer source facts
are now actual consequences of the original trace, not additional
hypotheses on the arbitrary principal determinacy model. -/
theorem zhu_actual_trace_fixed_both {w R Γ A S:M.Domain}
    (count:∃l:Nat→M.Domain,Function.Surjective l)(pc:Wd_proper_d (pairs CM))
    (real:Baire_d J w R)(top:TopGamma (M:=M) w R Γ)(trace:Trace (M:=M) R Γ)
    (ag:M.mem A Γ)(small:Seed (M:=M) A R S):
    let N:=relativeModel Z S
    let W:=la_model_zf_l S Z small.transitive
    let I:=kp_pair_l (ZF.modelsKP W)
    ∀ v θ x f g E₀:N.Domain,
      Baire_d I v (small.real Z)→Theta I (small.real Z) θ→
      N.mem x (small.real Z)→Kc_index_d I v f g→N.MemberSubset E₀ (small.real Z)→
      GhFixedGoal (M:=N) x f g E₀ (small.real Z)→
      ∃B C α β,GhFixedGoal (M:=N) x f g B (small.real Z)∧N.MemberSubset B (small.real Z)∧
        GhTwoSuslin W v (small.real Z) B∧Cm_d (small.real Z) B C∧
        N.mem α θ∧N.mem β θ∧GhOrdinaryProjection W v α B∧GhOrdinaryProjection W v β C∧
        GhPresented W v (small.real Z) θ B:=by
  classical
  intro N W I v θ x f g E₀ realN th xr idx es goal
  obtain ⟨T,big⟩:=seed_exists Z Γ R
  let D:=relativeModel Z T
  let WD:=la_model_zf_l T Z big.transitive
  let JD:=kp_pair_l (ZF.modelsKP WD)
  let outer:FullMap N M:=⟨Subtype.val,(la_inner_l Z small.transitive).inj,(la_inner_l Z small.transitive).full⟩
  have oo:= (la_inner_l Z small.transitive).ord
  have high:∀a,M.IsOrdinal a→∃m,M.mem a m∧M.IsRegularCardinal J m∧M.IsStrongLimitCardinal J m:=by
    intro a oa
    obtain ⟨m,am,wd⟩:=pc a oa
    obtain ⟨_,_,_,_,rg,sg,_,_⟩:=wd
    exact ⟨m,am,rg,sg⟩
  obtain ⟨enum,onto⟩:=count
  have count0:∃l:Nat→M.Domain,Function.Surjective l:=⟨enum,onto⟩
  let enumN:Nat→N.Domain:=fun n=>if h:La_d S (enum n) then ⟨enum n,h⟩ else v
  have countN:∃l:Nat→N.Domain,Function.Surjective l:=by
    refine ⟨enumN,?_⟩
    intro t
    obtain ⟨n,nt⟩:=onto t.val
    exact ⟨n,Subtype.ext (by simp [enumN,nt,t.property])⟩
  obtain ⟨sub,ub⟩:=(top A).mp ag
  obtain ⟨ada,e,inc,rr,trees⟩:=gh_trace_common_ad_scale_cover_l CM count0 pc real top trace sub ub small big
  let di:Im_d (M:=M) (N:=D) Subtype.val:=la_inner_l Z big.transitive
  have inner:Im_d e.map:=by
    refine ⟨e.inj,e.full,?_⟩
    intro a oa
    have oaM: M.IsOrdinal a.val:=(KP.kp_ord_image_l (ZF.modelsKP WD) K Subtype.val di.inj di.full).mp oa
    let b:N.Domain:=⟨a.val,la_ordinal_l S (ZF.models_kpi_l Z) small.transitive oaM⟩
    exact ⟨b,Subtype.ext (inc b)⟩
  have adplus:=gh_trace_local_ad_plus CM count0 pc real top trace ag small big
  obtain ⟨v',Λ,Q,F,U,ba,oΛ,pair,fs,tree,read⟩:=trees E₀ es
  have ve:v'=e.map v:=ba.1.eq_l WD.1 (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP WD) realN.1)
  subst v'
  let a0:N.Domain:=⟨A,small.contains_left Z⟩
  obtain ⟨S0,seed0⟩:=seed_exists W a0 (small.real Z)
  have all:∀y:N.Domain,La_d S0 y:=by
    have eqs:S0.val=S:=(seed0.image Z W (la_inner_l Z small.transitive)).unique Z small
    have id:S0=(⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩:N.Domain):=Subtype.ext eqs
    rw [id]
    exact la_model_all_l Z small.transitive
  have aSub:N.MemberSubset a0 (small.real Z):=fun a h=>sub a.val h
  obtain ⟨B,C,α,β,success,bs,scs,neg,al,bl,pt,nt⟩:=
    zhu_actual_fixed_scs_reflection W WD e CM outer inner countN oo count0 high realN adplus th aSub seed0 all xr idx es goal
      (rr.symm ▸ ba) ((ad_axiom_sat_l (ZF.modelsKP WD)).mp ada) oΛ pair fs tree (fun u _=>read u)
  obtain ⟨v0,θ0,real0,th0,ad0,dc0,_,_⟩:=adplus
  have we:v0=v:=real0.1.eq_l W.1 realN.1
  exact ⟨B,C,α,β,success,bs,scs,neg,al,bl,pt,nt,(gh_martin_two_suslin W realN ad0 (we ▸ dc0) th scs).1⟩

/-- The unchanged fixed decoder is represented by the actual successful
witness with two Θ-small trees, now presented by native Martin towers. -/
theorem zhu_actual_trace_fixed_decoder {w R Γ A S:M.Domain}
    (count:∃l:Nat→M.Domain,Function.Surjective l)(pc:Wd_proper_d (pairs CM))
    (real:Baire_d J w R)(top:TopGamma (M:=M) w R Γ)(trace:Trace (M:=M) R Γ)
    (ag:M.mem A Γ)(small:Seed (M:=M) A R S):
    let N:=relativeModel Z S
    let W:=la_model_zf_l S Z small.transitive
    let I:=kp_pair_l (ZF.modelsKP W)
    ∀ v θ x f g E₀:N.Domain,
      Baire_d I v (small.real Z)→Theta I (small.real Z) θ→
      N.mem x (small.real Z)→Kc_index_d I v f g→N.MemberSubset E₀ (small.real Z)→
      GhFixedGoal (M:=N) x f g E₀ (small.real Z)→
      GhDecoderWitness W v (small.real Z) θ (fun i=>[x,f,g].get i):=by
  intro N W I v θ x f g E₀ realN th xr idx es goal
  obtain ⟨B,_,_,_,success,_,_,_,_,_,_,_,pres⟩:=
    zhu_actual_trace_fixed_both CM count pc real top trace ag small v θ x f g E₀ realN th xr idx es goal
  exact ⟨decode,decode_closed,B,success,pres⟩

/-- The literal original f/g-marked graph, still using the fixed
decoder, has an actual presentation and two alphabet bounds below
the original Θ. This is the concrete graph form of the reflected
basis, not a change of the test or the generator model. -/
theorem zhu_actual_trace_fixed_graph {w R Γ A S:M.Domain}
    (count:∃l:Nat→M.Domain,Function.Surjective l)(pc:Wd_proper_d (pairs CM))
    (real:Baire_d J w R)(top:TopGamma (M:=M) w R Γ)(trace:Trace (M:=M) R Γ)
    (ag:M.mem A Γ)(small:Seed (M:=M) A R S):
    let N:=relativeModel Z S
    let W:=la_model_zf_l S Z small.transitive
    let I:=kp_pair_l (ZF.modelsKP W)
    ∀ v θ x f g E₀:N.Domain,
      Baire_d I v (small.real Z)→Theta I (small.real Z) θ→
      N.mem x (small.real Z)→Kc_index_d I v f g→N.MemberSubset E₀ (small.real Z)→
      GhFixedGoal (M:=N) x f g E₀ (small.real Z)→
      ∃ B C α β,GhTraceGraph W v (small.real Z) f g x B decode∧
        GhPresented W v (small.real Z) θ B∧Cm_d (small.real Z) B C∧
        N.mem α θ∧N.mem β θ∧GhOrdinaryProjection W v α B∧GhOrdinaryProjection W v β C:=by
  intro N W I v θ x f g E₀ realN th xr idx es goal
  obtain ⟨B,C,α,β,success,bs,_,neg,al,bl,pt,nt,pres⟩:=
    zhu_actual_trace_fixed_both CM count pc real top trace ag small v θ x f g E₀ realN th xr idx es goal
  have dc:=gh_relative_dc CM real ((top A).mp ag).1 small v realN.1
  exact ⟨B,C,α,β,(gh_trace_real_truth_dc W realN dc idx bs xr decode decode_closed).mp success,pres,neg,al,bl,pt,nt⟩

#print axioms zhu_actual_trace_fixed_both
#print axioms zhu_actual_trace_fixed_graph
#print axioms zhu_actual_trace_fixed_decoder
end UltimateL.RouteCol
