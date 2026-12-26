import RouteFLowExit


namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


local_alias "P₀" => ZF.models_kpi_l Z


section
variable {N : Structure.{0}} {cc : OrderedPairConvention} (I : cc.Interpretation N) (hE : Extensional N)
set_predicate HfOrdinalRequest / hfOrdinalRequest_m (x) in N using I, hE :=
  ⟪∃ w α z p t q, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isSuccessor_iff(α,w) ∧
    oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ od_eval_sat_l(q,x)⟫
end

theorem presented_of_ambient_low_ordinal_definition {w R θ x f g A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R) (ar : M.MemberSubset A R)
    (t : Seed (M:=M) A R S) (all : ∀ y,La_d S y) (yes : HfOrdinalRequest J x) :
    ∃ D, GhPresented Z w R θ D ∧ GhFixedGoal (M:=M) x f g D R := by
  have od : Od_d x := by
    obtain ⟨_,_,_,_,_,q,_,_,_,_,op⟩ := yes
    exact (od_code_range_l J Z).mpr ⟨q,op⟩
  let ψ : Formula 1 1 := hfOrdinalRequest_m (cc:=kpair_convention_l) .newest
  have cl : ψ.FreeClosed := hfOrdinalRequest_m_freeClosed _ rfl
  let env : Env M 1 := ⟨fun _=>x,fun _=>x⟩
  have sat : Formula.satisfies env ψ := (hfOrdinalRequest_sat_l J Z.1 env .newest).mpr yes
  obtain ⟨b,Y,F,_,lim,lev,_,_,_,_,⟨sY,ready⟩,xY,eq⟩ :=
    gh_select_od_limit_test Z real th ar t all xr od ψ cl
  have ty := ja_transitive_l S P₀ t.transitive lev.2
  have ry := plain_jensen_limit_rud Z lim lev
  let n : Nonempty {y // M.mem y Y} := ⟨⟨x,xY⟩⟩
  let N := rt_model_l Y n
  let I' := rt_pair_l ty n Z.1 (gh_rud_pair Z ry)
  let x' : N.Domain := ⟨x,xY⟩
  let env' : Env N 1 := ⟨fun _=>x',fun _=>x'⟩
  have inside : HfOrdinalRequest I' x' := (hfOrdinalRequest_sat_l I' (rt_model_ext_l Z.1 ty n) env' .newest).mp (eq.mpr sat)
  obtain ⟨v,a,z,p,t',q,vω,sc,pt,pq,od⟩ := inside
  have wy := ((gh_native_jensen_ready_height Z lev ty sY ready).2 w).mp (gh_native_ready_above_omega Z real t lev ty sY ready)
  have vEq := vω.eq_l (rt_model_ext_l Z.1 ty n) (rt_omega_l ty n Z.1 (⟨w,wy.1⟩:N.Domain) real.1)
  have av : M.SuccessorOf a.val w := by
    have ss := (rt_successor_l ty n Z.1 a v).mp sc
    have hv : v.val=w := congrArg Subtype.val vEq
    rw [←hv];exact ss
  have hit : GhFixedHit (M:=M) Y q.val x := ⟨q.property,xY,(gh_native_decode_read Z ty n ry q x').mpr od⟩
  have hh : GhHfHeight Z w q.val := ⟨a.val,z.val,p.val,t'.val,gh_pair_cert_ambient Z ((gh_pair_cert_read Z ty n ry a z t').mp pt),
    gh_pair_cert_ambient Z ((gh_pair_cert_read Z ty n ry t' p q).mp pq),av⟩
  obtain ⟨α,X,T,fr⟩ := (gh_cut_frames Z ty ry real.1 wy.1).mp hit
  exact low_original_presented_graph Z real ad dc th idx xr t lev sY ready fr ((gh_hf_height Z fr).mp hh)

theorem no_ambient_low_ordinal_definition {w R θ I x f g : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g) : ¬ HfOrdinalRequest J x := by
  intro h
  obtain ⟨A,S,ar,t,all⟩ := gap.generator
  obtain ⟨D,p,yes⟩ := presented_of_ambient_low_ordinal_definition Z gap.real gap.ad gap.dc gap.theta gap.idx gap.xr ar t all h
  exact gap.miss ⟨decode,decode_closed,D,yes,p⟩
#print axioms presented_of_ambient_low_ordinal_definition
#print axioms no_ambient_low_ordinal_definition
end UltimateL.RouteA
