import ColumnVpGrowingCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

theorem vp_pair_members_transitive {C p a b : M.Domain}
    (tr : M.TransitiveSet C) (pc : M.mem p C) (pair : KPair_d M p a b) :
    M.mem a C∧M.mem b C := by
  obtain ⟨s,sa,as⟩ := (kpair_union_l M pair a).mpr (.inl rfl)
  obtain ⟨t,tb,bs⟩ := (kpair_union_l M pair b).mpr (.inr rfl)
  exact ⟨tr s (tr p pc s sa) a as,tr t (tr p pc t tb) b bs⟩

/-- A genuine stage contains the exact prior chart and exact payload
restriction as elements, and both lie in a transitive enclosure. -/
theorem vp_grow_chart_stage {B P θ F α Y : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (edge : Rd_entry_d α Y F) :
    ∃H L U,M.IsRestrictionOf I H F α∧M.IsRestrictionOf I L P α∧
      M.TransitiveSet U∧M.mem U Y∧M.mem H U∧M.mem L U∧M.mem α U∧M.mem B U∧
      M.TransitiveSet Y∧Rd_closed_d Y∧
      (∀β Z',M.mem β α→Rd_entry_d β Z' F→M.mem Z' U) := by
  have aθ : M.mem α θ := (rec.1.2.2 α).mpr ⟨Y,edge⟩
  obtain ⟨H,hr,U,base,step⟩ := rec.2 α aθ Y edge
  obtain ⟨a,L,p,q,r,dom,Lr,pp,qq,rr,tc⟩ := base
  have aeq : a=α := Z.1.eq_of_same_members _ _ fun i=>(dom i).trans
    ((hr.isDomainOf rec.1.2.2 (rec.1.1.transitive α aθ)) i).symm
  subst a
  obtain ⟨pu,qu⟩ := vp_pair_members_transitive tc.1 tc.2.1 rr
  obtain ⟨hu,lu⟩ := vp_pair_members_transitive tc.1 pu pp
  obtain ⟨au,bu⟩ := vp_pair_members_transitive tc.1 qu qq
  have spec := jh_step_spec_l Kπ step
  refine ⟨H,L,U,hr,Lr,tc.1,spec.2.2,hu,lu,au,bu,jh_step_transitive_l Kπ tc.1 step,spec.1,?_⟩
  intro β Z' ba bZ
  obtain ⟨pair,pp',ph⟩ := (hr.2 β Z').mpr ⟨ba,bZ⟩
  exact (vp_pair_members_transitive tc.1 (tc.1 H hu pair ph) pp').2

theorem vp_grow_chart_mono {B P θ F α β X Y : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (ax : Rd_entry_d α X F) (by' : Rd_entry_d β Y F) (ab : M.mem α β) :
    M.mem X Y∧M.MemberSubset X Y := by
  obtain ⟨H,L,U,hr,lr,ut,uy,hu,lu,bu,base,yt,yc,old⟩ := vp_grow_chart_stage Z rec by'
  have xy := yt U uy X (old α X ab ax)
  exact ⟨xy,yt X xy⟩

/-- The actual union is a transitive rudimentary closure, not assumed
to be an inner ZF model. Its members have later transitive containers. -/
theorem vp_growing_union_exists {B P θ F : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (nonempty : ∃α,M.mem α θ)
    (limit : ∀α,M.mem α θ→∃β,M.mem β θ∧M.mem α β) :
    ∃D,M.TransitiveSet D∧Rd_closed_d D∧M.mem B D∧
      (∀x,M.mem x D↔∃α Y,Rd_entry_d α Y F∧M.mem x Y)∧
      (∀x,M.mem x D→∃U,M.mem U D∧M.TransitiveSet U∧M.mem x U)∧
      (∀α,M.mem α θ→M.mem α D) := by
  obtain ⟨V,vr⟩ := rd_fun_exists_l K .range F F F
  obtain ⟨D,dr⟩ := KP.exists_union K V
  have vread : ∀Y,M.mem Y V↔∃α,Rd_entry_d α Y F := vr
  have read x : M.mem x D↔∃α Y,Rd_entry_d α Y F∧M.mem x Y := by
    constructor
    · intro xd
      obtain ⟨Y,yv,xy⟩ := (dr x).mp xd
      obtain ⟨a,ay⟩ := (vread Y).mp yv
      exact ⟨a,Y,ay,xy⟩
    · rintro ⟨a,Y,ay,xy⟩
      exact (dr x).mpr ⟨Y,(vread Y).mpr ⟨a,ay⟩,xy⟩
  have tr : M.TransitiveSet D := by
    intro x xd y yx
    obtain ⟨a,X,ax,xx⟩ := (read x).mp xd
    obtain ⟨H,L,U,hr,lr,ut,ux,hu,lu,au,bu,xt,xc,old⟩ := vp_grow_chart_stage Z rec ax
    exact (read y).mpr ⟨a,X,ax,xt x xx y yx⟩
  have compare (x y : M.Domain) (xd : M.mem x D) (yd : M.mem y D) :
      ∃a Udummy,Rd_entry_d a Udummy F∧M.mem x Udummy∧M.mem y Udummy := by
    obtain ⟨a,X,ax,xx⟩ := (read x).mp xd
    obtain ⟨b,Y,by',yy⟩ := (read y).mp yd
    have aθ := (rec.1.2.2 a).mpr ⟨X,ax⟩
    have bθ := (rec.1.2.2 b).mpr ⟨Y,by'⟩
    rcases rec.1.1.wellOrder.linear.compare a aθ b bθ with eq|ab|ba
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      have same := rec.1.2.1.2 a X Y ax by'
      exact ⟨a,X,ax,xx,same.symm ▸ yy⟩
    · exact ⟨b,Y,by',(vp_grow_chart_mono Z rec ax by' ab).2 x xx,yy⟩
    · exact ⟨a,X,ax,xx,(vp_grow_chart_mono Z rec by' ax ba).2 y yy⟩
  have closed' : Rd_closed_d D := by
    intro k x y z xd yd zd t ht
    obtain ⟨a,X,ax,xx,yx⟩ := compare x y xd yd
    obtain ⟨b,B',bb,zb⟩ := (read z).mp zd
    have aθ := (rec.1.2.2 a).mpr ⟨X,ax⟩
    have bθ := (rec.1.2.2 b).mpr ⟨B',bb⟩
    have ⟨c,C,cC,xc,yc,zc⟩ : ∃c C,Rd_entry_d c C F∧M.mem x C∧M.mem y C∧M.mem z C := by
      rcases rec.1.1.wellOrder.linear.compare a aθ b bθ with eq|ab|ba
      · obtain rfl := Z.1.eq_of_same_members _ _ eq
        have same := rec.1.2.1.2 a X B' ax bb
        exact ⟨a,X,ax,xx,yx,same.symm ▸ zb⟩
      · have sub := (vp_grow_chart_mono Z rec ax bb ab).2
        exact ⟨b,B',bb,sub x xx,sub y yx,zb⟩
      · exact ⟨a,X,ax,xx,yx,(vp_grow_chart_mono Z rec bb ax ba).2 z zb⟩
    obtain ⟨H,L,U,hr,lr,ut,uc,hu,lu,au,bu,ct,cc,old⟩ := vp_grow_chart_stage Z rec cC
    exact (read t).mpr ⟨c,C,cC,cc k x y z xc yc zc t ht⟩
  have bD : M.mem B D := by
    obtain ⟨a,aθ⟩ := nonempty
    obtain ⟨Y,edge⟩ := (rec.1.2.2 a).mp aθ
    obtain ⟨H,L,U,hr,lr,ut,uy,hu,lu,au,bu,yt,yc,old⟩ := vp_grow_chart_stage Z rec edge
    exact (read B).mpr ⟨a,Y,edge,yt U uy B bu⟩
  refine ⟨D,tr,closed',bD,read,?_,?_⟩
  · intro x xd
    obtain ⟨a,X,ax,xx⟩ := (read x).mp xd
    obtain ⟨b,bθ,ab⟩ := limit a ((rec.1.2.2 a).mpr ⟨X,ax⟩)
    obtain ⟨Y,by'⟩ := (rec.1.2.2 b).mp bθ
    obtain ⟨H,L,U,hr,lr,ut,ux,hu,lu,au,bu,xt,xc,old⟩ := vp_grow_chart_stage Z rec ax
    exact ⟨X,(read X).mpr ⟨b,Y,by',(vp_grow_chart_mono Z rec ax by' ab).1⟩,xt,xx⟩
  · intro a aθ
    obtain ⟨X,ax⟩ := (rec.1.2.2 a).mp aθ
    obtain ⟨H,L,U,hr,lr,ut,ux,hu,lu,au,bu,xt,xc,old⟩ := vp_grow_chart_stage Z rec ax
    exact (read a).mpr ⟨a,X,ax,xt U ux a au⟩

#print axioms vp_grow_chart_stage
#print axioms vp_growing_union_exists
end UltimateL.RouteCol

