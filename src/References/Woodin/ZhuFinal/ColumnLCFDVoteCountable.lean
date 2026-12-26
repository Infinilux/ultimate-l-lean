import ColumnLCFDVoteMeasuresComplete
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
section
variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCMixedVoteSets / lcMixedVoteSets_m (D H len w κ f Y V) in L using C,Z,I,Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(V)∧∀j U,rd_entry0_sat_l(j,U,V)↔
     j∈w∧∃A,rd_entry0_sat_l(j,A,Y)∧LCVoteSet(D,H,len,j,κ,f,A,U)⟫
theorem mixed_vote_sets_exists {D H len w κ f Y:L.Domain}
    (yf:L.IsSetFunction I Y) (yd:L.IsDomainOf I w Y):
    ∃V,LCMixedVoteSets C D H len w κ f Y V∧L.IsSetFunction I V∧L.IsDomainOf I w V:=by
  obtain ⟨PP,pow⟩:=ZF.exists_powerSet Z len
  obtainₛ (point) V,vf,vr:=⟪j∈w ↦ U∈PP | ∃A,rd_entry0_sat_l(j,A,Y)∧LCVoteSet(D,H,len,j,κ,f,A,U)⟫ using I
  case value =>
    intro j jw
    obtain ⟨A,ja⟩:=(yd j).mp jw
    obtain ⟨U,ur⟩:=vote_set_exists C D H len j κ f A
    refine ⟨U,(pow U).mpr (fun i iu=>((ur i).mp iu).1),⟨A,ja,ur⟩,?_⟩
    rintro U' ⟨A',ja',ur'⟩
    obtain rfl:=yf.2 j A A' ja ja'
    exact Z.1.eq_of_same_members U U' (fun i=>(ur i).trans (ur' i).symm)
  exact ⟨V,⟨vf.1.1,vr⟩,vf.1,vf.2.1⟩
end
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "N" => hb_model_l Z p
local notation "V" => hb_model_zf_l Z p
local notation "I0" => kp_pair_l (ZF.modelsKP W)
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z E.base po c)
set_option maxHeartbeats 15000000 in
/-- 5.30: select one good code for the entire old ω-sequence.
All level votes then have a common stamped stage and a single
ω-sequence of local ranks. The old tree rank recovers a common
branch in Hb_p; no countable choice of independent support codes. -/
theorem actual_vote_countable {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    (ct:(hb_model_l Z q).mem c E.base.θ)
    (dc0:Dc_d IN F.w0)
    {H t:(hb_model_l Z p).Domain}
    (levels:Ef_levels_d F.w0 F.k0 H) (fiber:Es_fiber_d IN F.w0 F.c0 F.F H t):
    ∃g,Ef_fiber_d F.w0 F.k0 H g:=by
  let j:=lcVoteHODMap Z po
  have fnT:(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map t) E.base.v c:=by
    have h:=image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) j.map j.inj j.full (fn0_function_l (ZF.modelsKP V) fiber.1)
    have h1:(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map t) E.base.v (j.map F.c0):=Eq.mp (congrArg (fun b=>(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map t) b (j.map F.c0)) F.wEq) h
    exact Eq.mp (congrArg (fun b=>(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map t) E.base.v b) F.cEq) h1
  have to:Ob_d p (j.map t).val:=oa_bracket_l.mp (ha_oa_l t.property)
  obtain ⟨f,pC,fr,rank,pc,g1⟩:=strong_source_good_tuple Z E.base real ord xr deg pair so do' (ob_parameter_l Z p) ct fnT to 1 good
  have old:Ob_d pC p:=(ordered_pair_ob Z pc).1
  have fo:Ob_d pC f.val:=(ordered_pair_ob Z pc).2
  have so':Ob_d pC S:=ob_trans_l Z old so
  have do'':Ob_d pC d:=ob_trans_l Z old do'
  obtain ⟨P,HP⟩:=levels.1
  have hf':(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map H) E.base.v (j.map P):=
    F.wEq ▸ (image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) j.map j.inj j.full (fn0_function_l (ZF.modelsKP V) HP))
  obtain ⟨VS,vs,vf,vd⟩:=mixed_vote_sets_exists C (D:=E.base.D) (H:=E.base.T.H) (len:=E.base.T.len) (κ:=E.base.T.κ) (f:=f) hf'.1 hf'.2.1
  have large n B (nw:(hb_model_l Z q).mem n E.base.v) (nb:Rd_entry_d n B VS):StrongStageLarge Z E.base c B:=by
    obtain ⟨_,Y,ny,vr⟩:=(vs.2 n B).mp nb
    obtain ⟨n0,nw0,rfl⟩:=(j.full F.w0 n).mp (F.wEq.symm ▸ nw)
    obtain ⟨Y0,a,U,ny0,na,asub,au,yu⟩:=fiber.2 n0 nw0
    have ny':Rd_entry_d (j.map n0) (j.map Y0) (j.map H):=
      (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp ny0
    obtain rfl:=hf'.1.2 (j.map n0) Y (j.map Y0) ny ny'
    have na':Fn0_d (j.map n0) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
    have sub':(hb_model_l Z q).MemberSubset (j.map a) (j.map t):=(image_subset_iff_l j.map j.inj j.full).mpr asub
    have Yo:Ob_d pC (j.map Y0).val:=ob_trans_l Z old (oa_bracket_l.mp (ha_oa_l Y0.property))
    obtain ⟨B',vr',_,eq⟩:=vote_good_read Z E real ord xr deg pair so' do'' old g1 space ct fr rank nw na' sub' fo Yo
    have vote:=((vote_old_row Z E.base F nw0 na au).mp yu).2
    exact source_vote_set_unique Z E.base vr' vr ▸ eq.mp vote
  obtain ⟨i,ii,all⟩:=source_gx_counted_intersection Z E.base ct vf (fun n nw=>(vd n).mp nw) large
  obtain ⟨s⟩:=E.base.T.stage i ii
  obtain ⟨B,zb⟩:=(vd E.base.z).mp E.base.zw
  obtain ⟨_,Y,ny,vr⟩:=(vs.2 E.base.z B).mp zb
  obtain ⟨A,rA,_,_,_,_⟩:=(vote_set_stage_read C E.base.T ii s vr).mp (all E.base.z B E.base.zw zb)
  have af:=strong_tuple_type Z E rA
  have κord:=E.base.hart.1.mem E.base.T.kθ
  have cb:(hb_model_l Z q).MemberSubset s.c E.base.T.κ:=κord.transitive.memberSubset s.cκ
  have an:=fn0_of_function_l (ZF.modelsKP W) af
  have afn:Fn0_d E.base.v E.base.T.κ A:=by
    refine ⟨?_,?_,?_⟩
    · intro r ra
      obtain ⟨n,nw,α,ac,rp⟩:=an.1 r ra
      exact ⟨n,nw,α,cb α ac,rp⟩
    · intro n nw
      obtain ⟨α,ac,na⟩:=an.2.1 n nw
      exact ⟨α,cb α ac,na⟩
    · intro n _ α _ β _ na nb
      exact af.1.2 n α β na nb
  have out:Ef_fiber_d (j.map F.w0) (j.map F.k0) (j.map H) A:=by
    refine ⟨F.wEq.symm ▸ F.kEq.symm ▸ afn,?_⟩
    intro n nw
    have nw':(hb_model_l Z q).mem n E.base.v:=F.wEq ▸ nw
    obtain ⟨B,nb⟩:=(vd n).mp nw'
    obtain ⟨_,Y,ny,vr⟩:=(vs.2 n B).mp nb
    obtain ⟨b,by',bf,sub⟩:=(source_vote_present Z E.base ii s rA vr).mp (all n B nw' nb)
    exact ⟨Y,b,ny,by',F.kEq.symm ▸ bf,sub⟩
  exact vote_fiber_branch_down (hb_model_zfc_l Z p) C j F.wo dc0 F.smallSpec levels out
end
#print axioms actual_vote_countable
end UltimateL.RouteCol.LCFD

