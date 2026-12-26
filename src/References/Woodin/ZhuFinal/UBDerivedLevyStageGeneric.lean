import UBDerivedLevyStageMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_standard_stage_generic {ω A A₀ P R lam T U Q S B L X P' R' G F E H n δ C V Y D J₀ I₀:W.Domain}
    (hw:W.IsOmega ω) (nw:W.mem n ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (prod:Fp_product_d Z ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (idx:∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n))
    (sub:W.MemberSubset δ lam)
    (pref:Fp_prefix_d Z ω A n C V) (native:Levy Z ω δ Y D J₀)
    (map:Dmap_d C V C D J₀ D I₀)
    (spec:∀ p q,Entry_d W p q I₀↔W.mem p C∧W.mem q D∧Entry_d W p q H)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g) :
    ∀ q,Push_generic_d D J₀ I₀ (Fp_project_d J C g) q↔
      W.mem q D∧Push_generic_d P' R' H g q := by
  obtain ⟨pc,po⟩ := pref.product_read_l Z prod nw
  have in_full (d:W.Domain) (hd:W.mem d D) : W.mem d P' := vp_levy_sub_condition CW sub comp.native native hd
  have pg := prod.project_generic_l Z hw nw af pref generic
  have lift p (hp:Fp_project_d J C g p) : g p := by
    obtain ⟨pC,s,sg,sp⟩ := hp
    have pP := ((pc p).mp pC).1
    exact generic.upward s p sg pP ((prod.order s p).mpr ⟨(generic.proper s sg).1,pP,sp⟩)
  intro q
  constructor
  · rintro ⟨qD,p,x,gp,px,xq⟩
    obtain ⟨pC,xD,h⟩ := (spec p x).mp px
    exact ⟨qD,in_full q qD,p,x,lift p gp,h,(comp.native.order x q).mpr
      ⟨in_full x xD,in_full q qD,((native.order x q).mp xq).2.2⟩⟩
  · rintro ⟨qD,qP,p,x,gp,px,xq⟩
    obtain ⟨c,gc⟩ := pg.inhabited
    have cC := (pg.proper c gc).1
    obtain ⟨s,sg,sp,sc⟩ := generic.directed p c gp (lift c gc)
    have sP := (generic.proper s sg).1
    obtain ⟨m,mw,sa⟩ := (prod.conditions s).mp sP
    have ca := (pref.conditions c).mp cC
    have nm := ((prod.order s c).mp sc).2.2.domain_l J sa ca
    obtain ⟨r,cut,ra⟩ := sa.restrict_l Z nm
    have rC := (pref.conditions r).mpr ra
    have rg : Fp_project_d J C g r := ⟨rC,s,sg,fun i t it=>⟨t,((cut.2 i t).mp it).2,fun _ h=>h⟩⟩
    obtain ⟨y,sy⟩ := comp.fullMap.total s sP (fun e=>KP.mem_irrefl_d K P (e ▸ sP))
    have yq := (Levy.poset Z comp.native).trans y x q (comp.fullMap.domain s y sy).2.1
      (comp.fullMap.domain p x px).2.1 qP (comp.fullMap.mono s p y x sy px sp) xq
    obtain ⟨v,rv⟩ := map.total r rC (fun e=>KP.mem_irrefl_d K C (e ▸ rC))
    obtain ⟨_,vD,rvH⟩ := (spec r v).mp rv
    have restrict := vp_standard_stage_restrict CW hw prod comp idx cut sy rvH
    have qv : W.MemberSubset q v := fun a aq=>by
      obtain ⟨u,z,pa⟩ := ((native.conditions q).mp qD).1.1.1.1 a aq
      obtain ⟨ξ,ξδ,j,jw,pu,zξ⟩ := ((native.conditions q).mp qD).2 u z ⟨a,pa,aq⟩
      exact restrict.2 a ξ (((comp.native.order y q).mp yq).2.2 a aq) ⟨u,j,z,pa,pu⟩ ξδ
    exact ⟨qD,r,v,rg,rv,(native.order v q).mpr ⟨vD,qD,qv⟩⟩

#print axioms vp_standard_stage_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka
