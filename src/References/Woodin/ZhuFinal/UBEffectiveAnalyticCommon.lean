import UBEffectiveAnalyticPoset
import UBPointedInnerPoset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M V:Structure.{0}} (Z:M.Models ZF) (W:V.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 3500000

include Z W in
theorem eff_analytic_at_image (e:FullMap V M)
    {w R F N T y:V.Domain}(real:Baire_d I w R)(np:Npair_d I w N)(yr:V.mem y R):
    EffAnalyticAt W R F N T y↔EffAnalyticAt Z (e.map R) (e.map F) (e.map N) (e.map T) (e.map y):=by
  constructor
  · rintro ⟨x,xr,t,tr,rp,br⟩
    exact ⟨e.map x,e.mem.mpr xr,e.map t,e.mem.mpr tr,
      vp_rp_image Z W e np ((real.2 y).mp yr) ((real.2 x).mp xr) rp,(vp_branch_image_iff e).mp br⟩
  · rintro ⟨x,xr,t,tr,rp,br⟩
    obtain ⟨x0,xr0,rfl⟩:=(e.full R x).mp xr
    obtain ⟨t0,tr0,rfl⟩:=(e.full R t).mp tr
    obtain ⟨q,qf,pair⟩:=rp_exists_l I W np ((real.2 y).mp yr) ((real.2 x0).mp xr0)
    have eq:e.map q=e.map t0:=rp_unique_l J Z.1 (vp_rp_image Z W e np ((real.2 y).mp yr) ((real.2 x0).mp xr0) pair) rp
    exact ⟨x0,xr0,t0,tr0,e.inj eq ▸ pair,(vp_branch_image_iff e).mpr br⟩

include Z W in
theorem eff_analytic_only_image (e:FullMap V M)
    {w R H F N T:V.Domain}(real:Baire_d I w R)(np:Npair_d I w N):
    EffAnalyticOnly W w R H F N T↔EffAnalyticOnly Z (e.map w) (e.map R) (e.map H) (e.map F) (e.map N) (e.map T):=by
  constructor
  · rintro ⟨tree,pos⟩
    refine ⟨(vp_tree_image_iff e).mp tree,?_⟩
    intro c cr
    obtain ⟨c0,cr0,rfl⟩:=(e.full R c).mp cr
    obtain ⟨y,yr,yt,cy⟩:=pos c0 cr0
    exact ⟨e.map y,e.mem.mpr yr,(eff_analytic_at_image Z W e real np yr).mp yt,(vp_rud_le_image Z W e).mp cy⟩
  · rintro ⟨tree,pos⟩
    refine ⟨(vp_tree_image_iff e).mpr tree,?_⟩
    intro c cr
    obtain ⟨y,yr,yt,cy⟩:=pos (e.map c) (e.mem.mpr cr)
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    exact ⟨y0,yr0,(eff_analytic_at_image Z W e real np yr0).mpr yt,(vp_rud_le_image Z W e).mpr cy⟩

include Z W in
theorem eff_analytic_incl_image (e:FullMap V M)
    {w R F N T U:V.Domain}(real:Baire_d I w R)(np:Npair_d I w N):
    EffAnalyticIncl W R F N T U↔EffAnalyticIncl Z (e.map R) (e.map F) (e.map N) (e.map T) (e.map U):=by
  constructor
  · intro h y yr yt
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    exact (eff_analytic_at_image Z W e real np yr0).mp
      (h y0 yr0 ((eff_analytic_at_image Z W e real np yr0).mpr yt))
  · intro h y yr yt
    exact (eff_analytic_at_image Z W e real np yr).mpr
      (h (e.map y) (e.mem.mpr yr) ((eff_analytic_at_image Z W e real np yr).mp yt))

include Z in
theorem eff_analytic_poset_exists {w R H F N:M.Domain}:
    ∃Q O,(∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T)∧
      (∀T U,Rd_entry_d T U O↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F N T U)∧
      Cond_order_d M Q O Q∧M.IsSetRelation J O:=by
  obtainₛ Q,qr:=⟪T∈𝒫(F) | EffAnalyticOnly(w,R,H,F,N,T)⟫ using J
  obtainₛ O,orel,orr:=⟪T,U∈Q | EffAnalyticIncl(R,F,N,T,U)⟫ using J
  refine ⟨Q,O,fun T=>(qr T).trans ⟨And.right,fun h=>⟨h.1.1,h⟩⟩,orr,?_,orel.1⟩
  refine ⟨fun T tq=>(orr T T).mpr ⟨tq,tq,fun _ _ h=>h⟩,?_,?_⟩
  · intro T U V tq uq vq tu uv
    exact (orr T V).mpr ⟨tq,vq,fun y yr yt=>((orr U V).mp uv).2.2 y yr (((orr T U).mp tu).2.2 y yr yt)⟩
  · intro T tq tQ
    exact (KP.mem_irrefl_d K Q ((orr T Q).mp tQ).2.1).elim

include Z W in
/-- The literal analytic forcing, unlike the set of all cofinal real sets,
is common to any two full same-real all-ordinal models. -/
theorem eff_analytic_common (e:FullMap V M) {w R H F N:V.Domain}
    {Q O:M.Domain} (real:Baire_d I w R)(real':Baire_d J (e.map w) (e.map R))
    (np:Npair_d I w N)(space:Fseq_space_d J (e.map w) (e.map w) (e.map F))
    (ords:∀a,M.IsOrdinal a→∃i,e.map i=a)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z (e.map w) (e.map R) (e.map H) (e.map F) (e.map N) T)
    (orr:∀T U,Rd_entry_d T U O↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z (e.map R) (e.map F) (e.map N) T U)
    (orel:M.IsSetRelation J O):
    ∃Q0 O0:V.Domain,e.map Q0=Q∧e.map O0=O∧Cond_order_d V Q0 O0 Q0∧
      (∀T,V.mem T Q0↔EffAnalyticOnly W w R H F N T)∧
      (∀T U,Rd_entry_d T U O0↔V.mem T Q0∧V.mem U Q0∧EffAnalyticIncl W R F N T U):=by
  obtain ⟨Q0,O0,q0,o0,order,rel⟩:=eff_analytic_poset_exists W (w:=w) (R:=R) (H:=H) (F:=F) (N:=N)
  have eqQ:e.map Q0=Q:=by
    apply Z.1.eq_of_same_members
    intro T
    constructor
    · intro tq
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q0 T).mp tq
      exact (qr _).mpr ((eff_analytic_only_image Z W e real np).mp ((q0 T0).mp tq0))
    · intro tq
      obtain ⟨T0,et⟩:=vp_same_reals_tree_capture Z W e real' space ords ((qr T).mp tq).1.1
      subst T
      exact e.mem.mpr ((q0 T0).mpr ((eff_analytic_only_image Z W e real np).mpr ((qr _).mp tq)))
  have imrel:M.IsSetRelation J (e.map O0):=relation_image_l K0 K e.map e.full rel
  have eqO:e.map O0=O:=by
    apply imrel.eq_of_pairMember_iff Z.1 orel
    intro T U
    constructor
    · intro tu
      obtain ⟨T0,U0,t0,rfl,rfl⟩:=(image_entries_l e.map e.full rel T U).mp tu
      obtain ⟨tq,uq,sub⟩:=(o0 T0 U0).mp t0
      exact (orr _ _).mpr ⟨eqQ ▸ e.mem.mpr tq,eqQ ▸ e.mem.mpr uq,(eff_analytic_incl_image Z W e real np).mp sub⟩
    · intro tu
      obtain ⟨tq,uq,sub⟩:=(orr T U).mp tu
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q0 T).mp (eqQ.symm ▸ tq)
      obtain ⟨U0,uq0,rfl⟩:=(e.full Q0 U).mp (eqQ.symm ▸ uq)
      exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 T0 U0 O0).mp
        ((o0 T0 U0).mpr ⟨tq0,uq0,(eff_analytic_incl_image Z W e real np).mpr sub⟩)
  exact ⟨Q0,O0,eqQ,eqO,order,q0,o0⟩

#print axioms eff_analytic_common
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
