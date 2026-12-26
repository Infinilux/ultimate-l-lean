import UBDerivedBoundedRealPool
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpPoolRead / vp_pool_read_m (C H t d) in M :=
  ⟪∃ s p,rd_entry0_sat_l(d,s,C) ∧ p∈H ∧ rd_entry0_sat_l(s,p,t)⟫
set_predicate VpPoolReal / vp_pool_real_m (D C H t r) in M :=
  ⟪∀ d,d∈r ↔ d∈D ∧ VpPoolRead(C,H,t,d)⟫
set_predicate VpPoolCode / vp_pool_code_m (D C H U j i r) in M :=
  ⟪∃ t∈U,rd_entry0_sat_l(t,i,j) ∧ VpPoolReal(D,C,H,t,r)⟫

include Z in
theorem vp_stage_pool_inject {D C H U j μ R:M.Domain}
    (om:M.IsOrdinal μ) (ji:M.IsSetInjectionFromTo J j U μ)
    (total:∀ x,M.mem x R→∃ i,M.mem i μ∧VpPoolCode (M:=M) D C H U j i x) :
    M.CardinalLessOrEqual J R μ := by
  obtainₛ (point) f,ff,fr:=⟪x ∈ R ↦ i ∈ μ |
    VpPoolCode(D,C,H,U,j,i,x) ∧ ∀ k ∈ i, ¬VpPoolCode(D,C,H,U,j,k,x)⟫ using J
  case value =>
    intro x xr
    obtain ⟨i,im,ci⟩:=total x xr
    obtainₛ A,ar:=⟪i ∈ μ | VpPoolCode(D,C,H,U,j,i,x)⟫
    obtain ⟨i,ia,min⟩:=KP.mem_minimal_exists_d K ⟨i,(ar i).mpr ⟨im,ci⟩⟩
    obtain ⟨im,ci⟩:=(ar i).mp ia
    have minimal k (ki:M.mem k i):¬VpPoolCode (M:=M) D C H U j k x:=fun ck=>min k ((ar k).mpr ⟨om.transitive i im k ki,ck⟩) ki
    refine ⟨i,im,⟨ci,minimal⟩,?_⟩
    rintro k ⟨cj,mj⟩
    have cj0:=cj
    obtain ⟨t,tu,tj,_⟩:=cj
    have jm:=ji.1.output_mem_of_pairMember tj
    rcases KP.ordinal_trichotomy_l K (om.mem im) (om.mem jm) with eq|ij|ki
    · exact eq
    · exact (mj i ij ci).elim
    · exact (minimal k ki cj0).elim
  refine ⟨f,ff,fun x y i xi yi=>?_⟩
  obtain ⟨⟨t,tu,ti,tx⟩,_⟩:=((fr x i).mp xi).2
  obtain ⟨⟨u,uu,ui,uy⟩,_⟩:=((fr y i).mp yi).2
  obtain rfl:=ji.2 t u i ti ui
  exact Z.1.eq_of_same_members x y fun d=>(tx d).trans (uy d).symm

variable {Q L : M.Domain} (O : Cond_order_d M Q L Q) {G:M.Domain→Prop} (gen : Generic_d M Q L Q G)
local_alias "E" => extension_l M Z Q L Q G
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
include Z O gen in
/-- In each literal generic quotient, the fixed bounded name pool
actually bounds the cardinality of its whole real carrier. -/
theorem vp_pool_stage_reals_small {w D U μ b : M.Domain} (bg:G b)
    (hw:M.IsOmega w) (prod:M.IsCartesianProduct J D w w)
    (pool:Ck_pool_d Q b D U) (size:M.CardinalLessOrEqual J U μ) (oμ:M.IsOrdinal μ) :
    ∃ e:FullMap M E, (∀ a y,Gval_d M Q L Q G a y→e.map a=y) ∧
      ∃ R',Baire_d I (e.map w) R' ∧ E.CardinalLessOrEqual I R' (e.map μ) := by
  have bp:=(gen.proper b bg).1
  obtain ⟨em,ck,full,inj⟩:=check_map_l O Z gen bg
  let e:FullMap M E:=⟨em,inj,full⟩
  have ground a y (ay:Gval_d M Q L Q G a y): e.map a=y:=(gval_check_map_l O Z gen bg em ck a y).mp ay
  have ωE:=image_omega_kp_l e.map e.inj e.full Z KE hw
  obtain ⟨R',real⟩:=baire_exists_l I ZE ωE
  obtain ⟨n,hn,gn⟩:=generic_name_l Z bp
  obtain ⟨H,hH⟩:=name_value_l (R:=L) (z:=Q) (U:=G) hn
  have gh p:G p↔E.mem (e.map p) H:=by
    constructor
    · intro pg
      obtain ⟨s,check,_,_⟩:=zf_check_l M Z bp p
      exact (qval_mem_l O Z gen hH).mpr ⟨s,p,(gn s p).mpr ⟨(gen.proper p pg).1,check⟩,pg,ck p s check⟩
    · intro ph
      obtain ⟨s,q,sq,qg,val⟩:=(qval_mem_l O Z gen hH).mp ph
      have eq:=inj (qval_unique_l (ck q s ((gn s q).mp sq).2) val)
      exact eq ▸ qg
  obtain ⟨a,ca,_,_⟩:=zf_check_l M Z bp D
  obtain ⟨S,sd⟩:=entry_domain_l M Z a
  have checks s : M.mem s S↔∃ d,M.mem d D∧Check_d M b d s := by
    apply (sd s).trans
    constructor
    · rintro ⟨p,v,vs,vA⟩
      obtain ⟨d,t,hd,ct,pair⟩:=(check_mem_l M Z.1 (check_ind_l M Z) ca v).mp vA
      obtain ⟨eq,_⟩:=kpair_injective_l M vs pair
      exact ⟨d,hd,eq.symm ▸ ct⟩
    · rintro ⟨d,hd,ct⟩
      obtain ⟨v,pair⟩:=J.total s b
      exact ⟨b,v,pair,(check_mem_l M Z.1 (check_ind_l M Z) ca v).mpr ⟨d,s,hd,ct,pair⟩⟩
  obtainₛ (point) C,cf,cr:=⟪d ∈ D ↦ s ∈ S | Check_d(b,d,s)⟫ using J
  case value =>
    intro d dd
    obtain ⟨s,cs,_,_⟩:=zf_check_l M Z bp d
    exact ⟨s,(checks s).mpr ⟨d,dd,cs⟩,cs,fun u cu=>check_unique_l M Z.1 (check_ind_l M Z) b d s u cs cu⟩
  obtain ⟨j,ji⟩:=size
  have ce:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full cf
  have je:=image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ji
  have ent (i x t:M.Domain): Rd_entry_d (e.map i) (e.map x) (e.map t)↔Rd_entry_d i x t :=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 i x t).symm
  have read {t:M.Domain} (tu:M.mem t U) {x:E.Domain} (tx:Qval_d M Q L Q G t x) :
      VpPoolReal (M:=E) (e.map D) (e.map C) H (e.map t) x := by
    intro d
    constructor
    · intro dx
      obtain ⟨s,p,sp,pg,sv⟩:=(qval_mem_l O Z gen tx).mp dx
      obtain ⟨v,pair,vt⟩:=sp
      obtain ⟨s',p',d',pair',pp,dd,cs⟩:=(pool t).mp tu v vt
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair pair'
      have de:=qval_unique_l (ck d' s cs) sv
      subst d
      refine ⟨e.mem.mpr dd,e.map s,e.map p,(ent d' s C).mpr ?_,(gh p).mp pg,(ent s p t).mpr ⟨v,pair,vt⟩⟩
      · exact (cr d' s).mpr ⟨dd,cs⟩
    · rintro ⟨dd,s,p,ds,ph,sp⟩
      obtain ⟨d',dd',rfl⟩:=(e.full D d).mp dd
      obtain ⟨s',ss,rfl⟩:=(e.full S s).mp (ce.output_mem_of_pairMember ds)
      obtain ⟨v,pair,vt⟩:=sp
      obtain ⟨v',vt',rfl⟩:=(e.full t v).mp vt
      obtain ⟨s'',p',d'',pair',pp,ddd,cs⟩:=(pool t).mp tu v' vt'
      obtain ⟨se,pe⟩:=kpair_injective_l E (image_kpair_l e.map e.full pair') pair
      obtain rfl:=inj se
      subst p
      have c:=((cr d' s'').mp ((ent d' s'' C).mp ds)).2
      exact (qval_mem_l O Z gen tx).mpr ⟨s'',p',⟨v',pair',vt'⟩,(gh p').mpr ph,ck d' s'' c⟩
  have total x (xr:E.mem x R') : ∃ i,E.mem i (e.map μ)∧VpPoolCode (M:=E) (e.map D) (e.map C) H (e.map U) (e.map j) i x := by
    have xf:=(real.2 x).mp xr
    have prodE:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
    have sub:E.MemberSubset x (e.map D):=fun v vx=>by
      obtain ⟨a,aw,c,cw,pair⟩:=(fn0_of_function_l KE xf).1 v vx
      exact (prodE v).mpr ⟨a,aw,c,cw,pair⟩
    obtain ⟨t,tu,tx⟩:=pool.represent_l Z O bp ca gen (ck D a ca) sub
    obtain ⟨i,im,ti⟩:=ji.1.2.2 t tu
    exact ⟨e.map i,e.mem.mpr im,e.map t,e.mem.mpr tu,(ent t i j).mpr ti,read tu tx⟩
  have om:=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp oμ
  exact ⟨e,ground,R',real,vp_stage_pool_inject ZE om je total⟩

#print axioms vp_pool_stage_reals_small
end UltimateL.HODSeat.RelativeDegree.Vopenka
