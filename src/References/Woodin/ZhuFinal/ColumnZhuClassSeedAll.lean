import ColumnZhuClassPins
import ColumnDirectSeedAll
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_local_seed_all {R S tsec fi fS d:M.Domain}
    (frm:ZhuLocalFrame R S tsec)
    (fc:FactorConst R S fS) (fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x) (dd:M.mem d R):
    VpLocalTruth (vp_packet_seed_all_m (.bound 0) (.bound 1) (.bound 2))
      tsec (fun i:Fin 3=>[fS,fi,tsec].get i) d := by
  obtain ⟨T,dt,tf,tr⟩:=zhu_local_frame_at Z frm dd
  obtain ⟨k,pp,tc⟩:=frm.read d T dt
  have seed:Seed (M:=M) S d T:=⟨k,pp,tc⟩
  let N:=relativeModel Z T
  let W:=la_model_zf_l T Z tr
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  let s:N.Domain:=⟨S,seed.contains_left Z⟩
  let y:N.Domain:=⟨d,seed.contains_right Z⟩
  let t:N.Domain:=⟨T,la_seed_l T (ZF.models_kpi_l Z)⟩
  let u:Fin 3→N.Domain:=fun i=>[s,y,t].get i
  have ds:Rd_entry_d d S fS:=(factor_const_read Z fc d S).mpr ⟨dd,rfl⟩
  have dyd:Rd_entry_d d d fi:=(fic d d).mpr ⟨dd,rfl⟩
  have ur:∀i,Rd_entry_d d (u i).val ([fS,fi,tsec].get i):=
    Fin.cases ds (Fin.cases dyd (Fin.cases dt (fun i=>i.elim0)))
  have ck:VpPacketSeedAll (M:=N) s y t:=by
    obtain ⟨T',s'⟩:=seed_exists W s y
    obtain ⟨p',pp',tc'⟩:=s'
    have image:Seed (M:=M) S d T'.val:=⟨p'.val,image_pair_l e.map e.full pp',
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

include Z ZE in
theorem zhu_class_seed_all {e:FullMap M E} {w R S D b C μ P L o tsec fi fS:M.Domain}{H U r T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec)
    (fc:FactorConst R S fS) (fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U) (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T):
    let N:=zhuClassModel Z ZE base
    ∃s y t:N.Domain,s.val=U∧y.val=r∧t.val=T∧Seed (M:=N) s y t∧∀z:N.Domain,La_d t z := by
  let N:=zhuClassModel Z ZE base
  let W:=zhu_class_models_zf Z ZE base frm
  let s:N.Domain:=⟨U,fS,cv⟩
  let y:N.Domain:=⟨r,fi,xv⟩
  let t:N.Domain:=⟨T,tsec,tv⟩
  let fs:Fin 3→M.Domain:=fun i=>[fS,fi,tsec].get i
  let u:Fin 3→N.Domain:=fun i=>[s,y,t].get i
  have vals:∀i,ZhuClassValue Z e R S o H (fs i) (u i).val:=
    Fin.cases cv (Fin.cases xv (Fin.cases tv (fun i=>i.elim0)))
  let φ:Formula 1 3:=vp_packet_seed_all_m (.bound 0) (.bound 1) (.bound 2)
  have cl:φ.FreeClosed:=vp_packet_seed_all_m_freeClosed _ _ _ rfl rfl rfl
  have h:=zhu_class_full_los Z ZE base frm φ cl fs u vals (fun _=>t)
  obtain ⟨p,pg⟩:=base.gen.inhabited
  have hit:=h.mp ⟨p,pg,fun d dp=>zhu_local_seed_all Z frm fc fic (((base.pc p).mp (base.gen.proper p pg).1).1 d dp)⟩
  have read:VpPacketSeedAll (M:=N) s y t:=
    (vp_packet_seed_all_sat_l W (⟨u,fun _=>t⟩:Env N 3) _ _ _).mp hit
  exact ⟨s,y,t,rfl,rfl,rfl,read⟩

#print axioms zhu_local_seed_all
#print axioms zhu_class_seed_all
end UltimateL.RouteCol
