import ColumnReadyCollapseBound
import YesMetaZFC.SetTheory.RankImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000

theorem vp_small_transitive_code {κ l X : M.Domain}
    (lc : M.IsCardinal I l) (kl : M.mem κ l)
    (tr : M.TransitiveSet X) (small : M.CardinalLessOrEqual I X κ) :
    ∃D E r h,M.MemberSubset D l∧
      (∀p,M.mem p E→∃x y,M.mem x l∧M.mem y l∧KPair_d M p x y)∧
      (∀p,M.mem p r→∃x y,M.mem x l∧M.mem y l∧KPair_d M p x y)∧
      M.IsSetFunctionFromTo I r D l∧
      M.IsSetFunctionFromTo I h D X∧M.IsSetSurjectiveOnto I h D X∧
      (∀x y i j,Rd_entry_d x i r→Rd_entry_d y j r→Rd_entry_d y x E→M.mem j i)∧
      (∀x u,Rd_entry_d x u h→∀v,M.mem v u↔∃y,M.mem y D∧Rd_entry_d y x E∧Rd_entry_d y v h) := by
  obtain ⟨k,kf⟩ := small
  obtain ⟨D,dr⟩ := ZF.exists_range_of_setFunction Z I kf.1.1 kf.1.2.1
  have dk : M.MemberSubset D κ := fun d hd=>by
    obtain ⟨x,xd⟩ := (dr d).mp hd;exact kf.1.output_mem_of_pairMember xd
  have dl x (xd : M.mem x D) := lc.1.transitive κ kl x (dk x xd)
  have kd : M.IsSetFunctionFromTo I k X D := ⟨kf.1.1,kf.1.2.1,fun x xx=>by
    obtain ⟨d,_,xd⟩ := kf.1.2.2 x xx
    exact ⟨d,(dr d).mpr ⟨x,xd⟩,xd⟩⟩
  have ko : M.IsSetSurjectiveOnto I k X D := fun d dd=>by
    obtain ⟨x,xd⟩ := (dr d).mp dd
    exact ⟨x,kf.1.input_mem_of_pairMember xd,xd⟩
  obtain ⟨h,hb,ho⟩ := ZF.exists_inverseBijection Z I ⟨⟨kd,kf.2⟩,ko⟩
  have hf := hb.1
  obtain ⟨Q,prod⟩ := KP.kprod_exists_l K D D
  obtainₛ E,law := ⟪p∈Q | ∃y∈D,∃x∈D,kpair0_sat_l(p,y,x)∧∃v∈X,∃u∈X,
    rd_entry0_sat_l(y,v,h)∧rd_entry0_sat_l(x,u,h)∧v∈u⟫
  have edge y x : Rd_entry_d y x E↔M.mem y D∧M.mem x D∧∃v u,
      Rd_entry_d y v h∧Rd_entry_d x u h∧M.mem v u := by
    constructor
    · rintro ⟨p,pair,pe⟩
      obtain ⟨_,y',yd,x',xd,pair',v,_,u,_,yv,xu,vu⟩ := (law p).mp pe
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨yd,xd,v,u,yv,xu,vu⟩
    · rintro ⟨yd,xd,v,u,yv,xu,vu⟩
      obtain ⟨p,pair⟩ := I.total y x
      exact ⟨p,pair,(law p).mpr ⟨(prod p).mpr ⟨y,yd,x,xd,pair⟩,
        y,yd,x,xd,pair,v,hf.output_mem_of_pairMember yv,u,hf.output_mem_of_pairMember xu,yv,xu,vu⟩⟩
  obtain ⟨a,H,oa,Hf,Ho,Hread⟩ := ZF.rk_image_l I Z tr
  have smalla := ZF.ordinal_image_bound_l I Z (lc.1.mem kl) ⟨k,kf⟩ Hf Ho
  have al : M.mem a l := by
    have no : ¬M.CardinalLessOrEqual I l κ := fun le=>lc.2 κ kl
      (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (lc.1.transitive.memberSubset kl)) le)
    rcases KP.ordinal_trichotomy_l K oa lc.1 with eq|al|la
    · exact (no (eq ▸ smalla)).elim
    · exact al
    · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (oa.transitive.memberSubset la)
      obtain ⟨j,jj⟩ := smalla
      exact (no (ZF.exists_compositionInjection Z I ii jj)).elim
  obtain ⟨r,rf,read⟩ := ZF.exists_compositionFunction Z I hf Hf
  have rf' : M.IsSetFunctionFromTo I r D l := ⟨rf.1,rf.2.1,fun x xd=>by
    obtain ⟨i,ia,xi⟩ := rf.2.2 x xd
    exact ⟨i,lc.1.transitive a al i ia,xi⟩⟩
  refine ⟨D,E,r,h,dl,?_,?_,rf',hf,ho,?_,?_⟩
  · intro p pe
    obtain ⟨_,x,xd,y,yd,pair,_⟩ := (law p).mp pe
    exact ⟨x,y,dl x xd,dl y yd,pair⟩
  · intro p pr
    obtain ⟨x,y,pair⟩ := rf.1.1 p pr
    have xy : Rd_entry_d x y r := ⟨p,pair,pr⟩
    exact ⟨x,y,dl x (rf.input_mem_of_pairMember xy),rf'.output_mem_of_pairMember xy,pair⟩
  · intro x y i j xi yj yx
    obtain ⟨_,u,xu,ui⟩ := (read x i).mp xi
    obtain ⟨_,v,yv,vj⟩ := (read y j).mp yj
    obtain ⟨_,_,v',u',yv',xu',vu⟩ := (edge y x).mp yx
    obtain rfl := hf.1.2 _ _ _ xu xu'
    obtain rfl := hf.1.2 _ _ _ yv yv'
    exact ZF.rk_member_l I Z ((Hread v j).mp vj).2 ((Hread u i).mp ui).2 vu
  · intro x u xu v
    have xd := hf.input_mem_of_pairMember xu
    constructor
    · intro vu
      obtain ⟨y,yd,yv⟩ := ho v (tr u (hf.output_mem_of_pairMember xu) v vu)
      exact ⟨y,yd,(edge y x).mpr ⟨yd,xd,v,u,yv,xu,vu⟩,yv⟩
    · rintro ⟨y,yd,yx,yv⟩
      obtain ⟨_,_,v',u',yv',xu',vu⟩ := (edge y x).mp yx
      obtain rfl := hf.1.2 _ _ _ xu xu'
      obtain rfl := hf.1.2 _ _ _ yv yv'
      exact vu

theorem vp_ready_contains_small_transitive {w R A S U β κ l F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (lc : M.IsCardinal I l) (kl : M.mem κ l) (lb : M.mem l β) (fU : M.mem F U)
    (fn : M.IsSetFunctionFromTo I F R l) (fo : M.IsSetSurjectiveOnto I F R l) :
    ∃V,M.mem V U∧M.TransitiveSet V∧∀X,M.TransitiveSet X→M.CardinalLessOrEqual I X κ→M.mem X V := by
  obtain ⟨V,vU,vt,all⟩ := vp_ready_uniform_ordinal_collapse Z real ad seed lim lev su ready lb fU fn fo
  refine ⟨V,vU,vt,?_⟩
  intro X xt size
  obtain ⟨D,E,r,h,ds,es,rs,rf,hf,ho,down,coll⟩ := vp_small_transitive_code Z lc kl xt size
  exact (all D E r X h ds es rs rf hf ho down coll).2

#print axioms vp_small_transitive_code
#print axioms vp_ready_contains_small_transitive
end UltimateL.RouteCol

