import UBDerivedLevyStageRestrict
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 8000000

include CW in
theorem vp_source_extend_domain {ω A A₀ P R n p:W.Domain}
    (hw:W.IsOmega ω) (nw:W.mem n ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (prod:Fp_product_d Z ω A P R) (pP:W.mem p P) :
    ∃ s m,W.mem s P∧Entry_d W s p R∧W.mem m ω∧Fp_at_d J ω A m s∧W.MemberSubset n m := by
  obtain ⟨m,mw,pa⟩ := (prod.conditions p).mp pP
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem mw) with e|lt|gt
  · exact ⟨p,m,pP,(prod.order_l Z).refl p pP,mw,pa,fun i h=>e ▸ h⟩
  · exact ⟨p,m,pP,(prod.order_l Z).refl p pP,mw,pa,((hw.isOrdinal K).mem mw).transitive.memberSubset lt⟩
  · obtain ⟨s,sa,cut,sp⟩ := pa.pad_l Z hw nw af (((hw.isOrdinal K).mem nw).transitive.memberSubset gt)
    have sP := (prod.conditions s).mpr ⟨n,nw,sa⟩
    exact ⟨s,n,sP,(prod.order s p).mpr ⟨sP,pP,sp⟩,
      nw,sa,fun _ h=>h⟩

include CW in
theorem vp_cut_lower {ω A n p r q:W.Domain}
    (qa:Fp_at_d J ω A n q) (cut:W.IsRestrictionOf J r p n) (le:Fp_le_d J p q) :
    Fp_le_d J r q := by
  intro i s is
  obtain ⟨t,it,st⟩ := le i s is
  exact ⟨t,(cut.2 i t).mpr ⟨(qa.domain i).mpr ⟨s,is⟩,it⟩,st⟩

include CW in
theorem vp_standard_stage_map {ω A A₀ P R lam T U Q S B L X P' R' G F E H n δ C V Y D J₀:W.Domain}
    (hw:W.IsOmega ω) (nw:W.mem n ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (prod:Fp_product_d Z ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (idx:∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n))
    (od:W.IsOrdinal δ) (sub:W.MemberSubset δ lam)
    (pref:Fp_prefix_d Z ω A n C V) (native:Levy Z ω δ Y D J₀) :
    ∃ I₀,Dmap_d C V C D J₀ D I₀∧
      ∀ p q,Entry_d W p q I₀↔W.mem p C∧W.mem q D∧Entry_d W p q H := by
  obtain ⟨pc,po⟩ := pref.product_read_l Z prod nw
  have in_full (d:W.Domain) (hd:W.mem d D) : W.mem d P' := vp_levy_sub_condition CW sub comp.native native hd
  have in_stage p q (pC:W.mem p C) (pq:Entry_d W p q H) : W.mem q D :=
    vp_standard_stage_image CW hw prod comp idx od native ((pc p).mp pC).2 pq
  let ρ : Env W 1 := ⟨fun _=>H,fun _=>H⟩
  let φ : BinarySchema 1 := {code:=closedₛ entry_m (.bound 1) .newest (.bound 2)}
  have sat p q : φ.denote ρ p q↔Entry_d W p q H := by
    simp only [φ,schema_eval]; exact entry_sat_l W Z.1 _ _ _ _
  obtain ⟨I₀,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=C) (target:=D)
    (fun p pC=>by
      obtain ⟨q,pq⟩ := comp.fullMap.total p ((pc p).mp pC).1 (fun e=>KP.mem_irrefl_d K P (e ▸ ((pc p).mp pC).1))
      exact ⟨q,(sat p q).mpr pq⟩)
    (fun p _ q r h k=>comp.fullMap.functional p q r ((sat p q).mp h) ((sat p r).mp k))
    (fun p q pC h=>in_stage p q pC ((sat p q).mp h))
  have spec p q : Entry_d W p q I₀↔W.mem p C∧W.mem q D∧Entry_d W p q H := by
    refine (read p q).trans ⟨fun ⟨pC,h⟩=>⟨pC,in_stage p q pC ((sat p q).mp h),(sat p q).mp h⟩,
      fun ⟨pC,_,h⟩=>⟨pC,(sat p q).mpr h⟩⟩
  refine ⟨I₀,⟨fun p hp _=>(fn.2.2 p hp).imp fun _ h=>h.2,?_,fn.1.2,?_,?_,?_⟩,spec⟩
  · intro p q pq
    obtain ⟨pC,qD,h⟩ := (spec p q).mp pq
    exact ⟨⟨pC,fun e=>KP.mem_irrefl_d K C (e ▸ pC)⟩,qD,fun e=>KP.mem_irrefl_d K D (e ▸ qD)⟩
  · intro p q x y px qy pq
    obtain ⟨pC,xD,h⟩ := (spec p x).mp px
    obtain ⟨qC,yD,k⟩ := (spec q y).mp qy
    have xy := comp.fullMap.mono p q x y h k ((po p q).mp pq).2.2
    exact (native.order x y).mpr ⟨xD,yD,((comp.native.order x y).mp xy).2.2⟩
  · intro p q x y px qy cmp
    obtain ⟨pC,xD,h⟩ := (spec p x).mp px
    obtain ⟨qC,yD,k⟩ := (spec q y).mp qy
    obtain ⟨d,dx,dy⟩ := cmp
    have dP := in_full d dx.1
    have full_cmp : Cmp_d W P' R' P' x y :=
      ⟨d,⟨dP,fun e=>KP.mem_irrefl_d K P' (e ▸ dP),(comp.native.order d x).mpr
        ⟨dP,in_full x xD,((native.order d x).mp dx.2.2).2.2⟩⟩,
        (comp.native.order d y).mpr ⟨dP,in_full y yD,((native.order d y).mp dy).2.2⟩⟩
    obtain ⟨s,sp,sq⟩ := comp.fullMap.compat p q x y h k full_cmp
    obtain ⟨m,mw,sa⟩ := (prod.conditions s).mp sp.1
    have pa := (pref.conditions p).mp pC
    have qa := (pref.conditions q).mp qC
    have lep := ((prod.order s p).mp sp.2.2).2.2
    have leq := ((prod.order s q).mp sq).2.2
    obtain ⟨r,cut,ra⟩ := sa.restrict_l Z (lep.domain_l J sa pa)
    have rC := (pref.conditions r).mpr ra
    exact ⟨r,⟨rC,fun e=>KP.mem_irrefl_d K C (e ▸ rC),
      (pref.order r p).mpr ⟨rC,pC,vp_cut_lower CW pa cut lep⟩⟩,
      (pref.order r q).mpr ⟨rC,qC,vp_cut_lower CW qa cut leq⟩⟩
  · intro q qD _
    have qP := in_full q qD
    obtain ⟨p,x,px,xq⟩ := comp.fullMap.dense q qP (fun e=>KP.mem_irrefl_d K P' (e ▸ qP))
    obtain ⟨s,m,sP,sp,mw,sa,nm⟩ := vp_source_extend_domain CW hw nw af prod (comp.fullMap.domain p x px).1.1
    obtain ⟨y,sy⟩ := comp.fullMap.total s sP (fun e=>KP.mem_irrefl_d K P (e ▸ sP))
    have yq := (Levy.poset Z comp.native).trans y x q (comp.fullMap.domain s y sy).2.1 (comp.fullMap.domain p x px).2.1 qP
      (comp.fullMap.mono s p y x sy px sp) xq
    obtain ⟨r,cut,ra⟩ := sa.restrict_l Z nm
    have rC := (pref.conditions r).mpr ra
    obtain ⟨v,vD,rv⟩ := fn.2.2 r rC
    have rvH := ((spec r v).mp rv).2.2
    have restrict := vp_standard_stage_restrict CW hw prod comp idx cut sy rvH
    have qv : W.MemberSubset q v := fun a aq=>by
      obtain ⟨u,z,pa⟩ := ((native.conditions q).mp qD).1.1.1.1 a aq
      obtain ⟨ξ,ξδ,j,jw,pu,zξ⟩ := ((native.conditions q).mp qD).2 u z ⟨a,pa,aq⟩
      exact restrict.2 a ξ (((comp.native.order y q).mp yq).2.2 a aq) ⟨u,j,z,pa,pu⟩ ξδ
    exact ⟨r,v,rv,(native.order v q).mpr ⟨vD,qD,qv⟩⟩

#print axioms vp_standard_stage_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
