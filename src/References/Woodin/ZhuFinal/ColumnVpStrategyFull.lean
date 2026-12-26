import ColumnVpStrategyRud
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem vp_finite_read_image (e : FullMap N M) {w T Q A c y h m : N.Domain} :
    VpFiniteRead (M:=N) w T Q A c y h m ↔
    VpFiniteRead (M:=M) (e.map w) (e.map T) (e.map Q) (e.map A) (e.map c) (e.map y) (e.map h) (e.map m) := by
  let ρ : Env N 8 := ⟨fun i=>[w,T,Q,A,c,y,h,m].get i,fun _=>w⟩
  exact (vpFiniteRead_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l e.map e.inj e.full (vp_finite_read_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)) ρ).trans
      (vpFiniteRead_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)))

include Z W in
theorem vp_entry_pull (e : FullMap N M) {F : N.Domain} {y v : M.Domain}
    (edge : Rd_entry_d y v (e.map F)) :
    ∃y' v',Rd_entry_d y' v' F∧e.map y'=y∧e.map v'=v := by
  obtain ⟨p,pair,pf⟩ := edge
  obtain ⟨p',pf',eq⟩ := (e.full F p).mp pf
  have pair' : KPair_d M (e.map p') y v := eq.symm ▸ pair
  obtain ⟨y',v',pair'',yy,vv⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pair'
  exact ⟨y',v',⟨p',pair'',pf'⟩,yy,vv⟩

theorem vp_prestrategy_full_down (e : FullMap N M) {w R T F : N.Domain}
    (real : Baire_d J w R)
    (cont : VpStrategicPrestrategy Z (e.map w) (e.map R) (e.map T) (e.map F)) :
    VpStrategicPrestrategy W w R T F := by
  obtain ⟨V,ff,rows⟩ := cont.1
  obtain ⟨V',vr⟩ := rd_fun_exists_l (ZF.modelsKP W) .range F F F
  have vr' : ∀v,N.mem v V'↔∃y,Rd_entry_d y v F := vr
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have ffM : M.IsSetFunctionFromTo I (e.map F) (e.map R) (e.map V') := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro y yr
    obtain ⟨ν,νV,yν⟩ := ff.2.2 y yr
    obtain ⟨y',ν',edge,yeq,νeq⟩ := vp_entry_pull Z W e yν
    exact ⟨ν,νeq ▸ e.mem.mpr ((vr' ν').mpr ⟨y',edge⟩),yν⟩
  have ff' := function_down Z W e ffM
  have rows' (v : N.Domain) (vv : N.mem v V') : N.IsSetFunctionFromTo J v T w := by
    obtain ⟨y,yv⟩ := (vr' v).mp vv
    exact function_down Z W e (rows (e.map v) (ff.output_mem_of_pairMember ((ent ..).mp yv)))
  refine ⟨⟨V',ff',rows'⟩,?_⟩
  intro y y' ν ν' h n m m' yν y'ν' nw hf ag hm hm'
  have hM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
  have agM : TrackPrefixAgree (M:=M) (e.map n) (e.map y) (e.map y') := by
    intro k kn a p ka kp
    obtain ⟨k',kn',rfl⟩ := (e.full n k).mp kn
    have fy := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((real.2 y).mp (ff'.input_mem_of_pairMember yν))
    have fy' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((real.2 y').mp (ff'.input_mem_of_pairMember y'ν'))
    obtain ⟨a',av,rfl⟩ := (e.full w a).mp (fy.output_mem_of_pairMember ka)
    obtain ⟨p',pv,rfl⟩ := (e.full w p).mp (fy'.output_mem_of_pairMember kp)
    have eq := W.1.eq_of_same_members _ _ (ag k' kn' a' p' ((ent ..).mpr ka) ((ent ..).mpr kp))
    exact congrArg e.map eq ▸ fun _=>Iff.rfl
  have eq := Z.1.eq_of_same_members _ _ (cont.2 (e.map y) (e.map y') (e.map ν) (e.map ν') (e.map h) (e.map n) (e.map m) (e.map m')
    ((ent ..).mp yν) ((ent ..).mp y'ν') (e.mem.mpr nw) hM agM ((ent ..).mp hm) ((ent ..).mp hm'))
  exact e.inj eq ▸ fun _=>Iff.rfl

/-- Recover the original strategic move in an actual rud closure that
contains the local reals and arithmetic basis. The real code is
constructed in the local full model, never chosen from outside it. -/
theorem vp_prestrategy_full_rud_capture (e : FullMap N M) {w R T Q A F : N.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w T)
    (prod : N.IsCartesianProduct J Q T T)
    (inj : N.IsSetInjectionFromTo J A Q w)
    (cont : VpStrategicPrestrategy Z (e.map w) (e.map R) (e.map T) (e.map F))
    {C U : M.Domain}
    (closed' : Rd_closed_d C) (trans : M.TransitiveSet C)
    (uc : M.mem U C) (ut : M.TransitiveSet U)
    (wu : M.mem (e.map w) U) (ru : M.mem (e.map R) U) (tu : M.mem (e.map T) U)
    (qu : M.mem (e.map Q) U) (au : M.mem (e.map A) U) : M.mem (e.map F) C := by
  have down := vp_prestrategy_full_down Z W e real cont
  obtain ⟨c,cr,read⟩ := vp_finite_prestrategy_real_code W real space prod inj down
  have cu := ut _ ru _ (e.mem.mpr cr)
  apply vp_rud_prestrategy_decode Z closed' trans uc ut wu ru tu qu au cu cont
  intro y ν h m yν ht
  obtain ⟨V,ff,rows⟩ := cont.1
  obtain ⟨y',ν',edge,rfl,rfl⟩ := vp_entry_pull Z W e yν
  obtain ⟨h',h't,rfl⟩ := (e.full T h).mp ht
  have νf := rows _ (ff.output_mem_of_pairMember ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp edge))
  by_cases mW : M.mem m (e.map w)
  · obtain ⟨m',mw',rfl⟩ := (e.full w m).mp mW
    exact ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).symm.trans
      ((read y' ν' h' m' edge h't).trans (vp_finite_read_image Z W e)))
  · refine ⟨fun h=>(mW (νf.output_mem_of_pairMember h)).elim,?_⟩
    rintro ⟨s,st,p,pq,n,nw,psh,pn,len,sy,nm⟩
    have cf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((real.2 c).mp cr)
    exact (mW (cf.output_mem_of_pairMember nm)).elim

#print axioms vp_prestrategy_full_down
#print axioms vp_prestrategy_full_rud_capture
end UltimateL.RouteCol

