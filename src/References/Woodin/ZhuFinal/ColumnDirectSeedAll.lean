import ColumnDirectAllOrd
import ColumnCollapseNameInLa
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate VpPacketSeedAll / vp_packet_seed_all_m (S x T) in M using Z.1,K :=
  ⟪(∃p,pair0_sat_l(p,S,x)∧tc_sat_l(p,T))∧∀y,la_sat_l(T,y)⟫

include Z in
theorem vp_local_seed_all {w cf x D A a U o tsec fx d:M.Domain}
    (_base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    (fxc:FactorConst D x fx) (dd:M.mem d D):
    VpLocalTruth (vp_packet_seed_all_m (.bound 0) (.bound 1) (.bound 2))
      tsec (fun i:Fin 3=>[cf,fx,tsec].get i) d := by
  obtain ⟨T,dt,tf,tr⟩:=vp_local_frame_at Z frm dd
  obtain ⟨S,k,ds,pp,tc⟩:=frm.read d T dt
  have seed:Seed (M:=M) S x T:=⟨k,pp,tc⟩
  let N:=relativeModel Z T
  let W:=la_model_zf_l T Z tr
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  let s:N.Domain:=⟨S,seed.contains_left Z⟩
  let y:N.Domain:=⟨x,seed.contains_right Z⟩
  let t:N.Domain:=⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩
  let u:Fin 3→N.Domain:=fun i=>[s,y,t].get i
  have dyd:Rd_entry_d d x fx:=(factor_const_read Z fxc d x).mpr ⟨dd,rfl⟩
  have ur:∀i,Rd_entry_d d (u i).val ([cf,fx,tsec].get i):=
    Fin.cases ds (Fin.cases dyd (Fin.cases dt (fun i=>i.elim0)))
  have ck:VpPacketSeedAll (M:=N) s y t:=by
    obtain ⟨T',s'⟩:=seed_exists W s y
    obtain ⟨p',pp',tc'⟩:=s'
    have image:Seed (M:=M) S x T'.val:=⟨p'.val,image_pair_l e.map e.full pp',
      Tc_d.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) e.map e.inj e.full tc'⟩
    have eq:T'=t:=Subtype.ext (image.unique Z seed)
    exact ⟨eq ▸ (show Seed (M:=N) s y T' from ⟨p',pp',tc'⟩),la_model_all_l Z tr⟩
  let ρ:Env N 3:=⟨u,fun _=>t⟩
  have sat:Formula.satisfies ρ (vp_packet_seed_all_m (.bound 0) (.bound 1) (.bound 2)):=
    (vp_packet_seed_all_sat_l W ρ _ _ _).mpr ck
  let v:Fin 4→M.Domain:=fin_cases T (fun i=>(u i).val)
  refine ⟨v,Fin.cases dt ur,?_⟩
  exact (la_rel_sat_l (ZF.models_kpi_l Z) T tr _ (vp_packet_seed_all_m_freeClosed _ _ _ rfl rfl rfl)
    ρ (⟨v,fun _=>d⟩:Env M 4) .newest (fun i=>.bound i.succ) rfl (fun _=>rfl)).mpr sat

include Z in
theorem vp_class_seed_all {w cf x D A a U o tsec fx P T:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec)
    (fxc:FactorConst D x fx)
    (cv:VpClassValue Z cf x D a U o cf P) (xv:VpClassValue Z cf x D a U o fx x)
    (tv:VpClassValue Z cf x D a U o tsec T):
    let N:=vpClassModel Z base
    ∃s y t:N.Domain,s.val=P∧y.val=x∧t.val=T∧Seed (M:=N) s y t∧∀z:N.Domain,La_d t z := by
  let N:=vpClassModel Z base
  let W:=vp_class_models_zf Z base frm
  let s:N.Domain:=⟨P,cf,cv⟩
  let y:N.Domain:=⟨x,fx,xv⟩
  let t:N.Domain:=⟨T,tsec,tv⟩
  let fs:Fin 3→M.Domain:=fun i=>[cf,fx,tsec].get i
  let u:Fin 3→N.Domain:=fun i=>[s,y,t].get i
  have vals:∀i,VpClassValue Z cf x D a U o (fs i) (u i).val:=
    Fin.cases cv (Fin.cases xv (Fin.cases tv (fun i=>i.elim0)))
  let φ:Formula 1 3:=vp_packet_seed_all_m (.bound 0) (.bound 1) (.bound 2)
  have cl:φ.FreeClosed:=vp_packet_seed_all_m_freeClosed _ _ _ rfl rfl rfl
  have h:=vp_class_full_los Z base frm φ cl fs u vals (fun _=>t)
  have hit:=h.mp ⟨D,base.ultra.1.2.1,fun d dd=>vp_local_seed_all Z base frm fxc dd⟩
  have read:VpPacketSeedAll (M:=N) s y t:=
    (vp_packet_seed_all_sat_l W (⟨u,fun _=>t⟩:Env N 3) _ _ _).mp hit
  exact ⟨s,y,t,rfl,rfl,rfl,read⟩

#print axioms vp_local_seed_all
#print axioms vp_class_seed_all
end UltimateL.RouteCol

