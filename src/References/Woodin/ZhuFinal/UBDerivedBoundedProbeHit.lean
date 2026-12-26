import UBDerivedBoundedProbeTable
import UBDerivedHomOldSCS
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {G:W.Domain→Prop}
local_alias "E"=>extension_l W Z P R P G
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 3000000

include CW in
theorem vp_probe_small_levy_bound {w α κ P R K0:W.Domain}
    (hw:W.IsOmega w)(wk:W.mem w κ)(ak:W.mem α κ)
    (reg:W.IsRegularCardinal I κ)(sl:W.IsStrongLimitCardinal I κ)
    (low:Levy Z w α K0 P R):
    ∃ μ,W.mem μ κ∧W.CardinalLessOrEqual I P μ:=by
  obtain ⟨V,rank⟩:=ZF.v_exists_l I Z reg.isCardinal.1
  have wV:=ZF.v_ordinal_mem_l I Z rank wk
  have aV:=ZF.v_ordinal_mem_l I Z rank ak
  have kV:=ZF.v_product_mem_l I Z rank reg.isLimitOrdinal aV wV low.positions
  obtain ⟨X,cart⟩:=ZF.exists_cartesianProduct Z I K0 α
  have xV:=ZF.v_product_mem_l I Z rank reg.isLimitOrdinal kV aV cart
  obtain ⟨Q,pow⟩:=ZF.exists_powerSet Z X
  have qV:=v_power_mem_l I rank reg.isLimitOrdinal xV pow
  have pV:=v_subset_mem_l I rank qV (show W.MemberSubset P Q from by
    intro p hp
    have fn:=((low.conditions p).mp hp).1.1
    apply (pow p).mpr
    intro a ha
    obtain ⟨x,y,pair⟩:=fn.1.1 a ha
    have xy:=fn.2 x y ⟨a,pair,ha⟩
    exact (cart a).mpr ⟨x,xy.1,y,xy.2,pair⟩)
  obtain ⟨μ,mk,f,hf⟩:=ZFC.inaccessible_member_small_l CW hw wk reg sl rank pV
  exact ⟨μ,mk,f,hf⟩

include CW in
theorem vp_fixed_probe_stage_hit (count:∃d:Nat→W.Domain,Function.Surjective d)
    {B Rw H D:W.Domain} (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃ κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    (s:Stage) {x:s.model.Domain} (xr:Fn0_d (s.j.map w) (s.j.map w) x):
    ∃ α p κ Q L μ Y F T S,W.mem α lam∧Rd_entry_d α p H∧
      VpProbePacket (M:=W) p κ Q L μ Y F T S∧W.mem μ lam∧GroundPair Z w Rw B μ Y F T S∧
      let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
      ∃ b,s.model.IsSetFunctionFromTo J b (s.j.map w) (s.j.map Y)∧
        (Branch_d (s.j.map F) (s.j.map T) b∨Branch_d (s.j.map F) (s.j.map S) b)∧
        s.model.IsLeftFunctionProjection J x b (s.j.map w) (s.j.map w) :=by
  obtain ⟨δ,δl,αδ,wδ,rδ,sδ⟩:=cof s.α s.lt
  obtain ⟨β,βδ,small⟩:=vp_probe_small_levy_bound CW hw wδ αδ rδ sδ s.low
  have βl:=ol.transitive δ δl β βδ
  obtain ⟨p,pD,βp⟩:=tab.2.2 β βl
  obtain ⟨κ,Q,L,μ,Y,F,T,S,pack,βκ,κl,card,space,order,μl,pair,comp⟩:=read β p βp
  have OQ:Cond_order_d W Q L Q:=⟨fun a aq=>(order a a).mpr ⟨aq,aq,fun _ h=>h⟩,
    fun a b c aq _ cq ab bc=>(order a c).mpr ⟨aq,cq,fun x hx=>((order a b).mp ab).2.2 x (((order b c).mp bc).2.2 x hx)⟩,
    fun p _ pq=>(KP.mem_irrefl_d K Q ((order p Q).mp pq).2.1).elim⟩
  obtain ⟨j,ji⟩:=ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset βκ)
  obtain ⟨f,fi⟩:=small
  have size:=ZF.exists_compositionInjection Z I fi ji
  have cov:=force_cover_of_collapse CW count (Levy.poset Z s.low) hw card size space OQ order
    pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1
    (force_cover_of_complement Z OQ ((qComplements_iff Q L w Y F T S).mp comp))
  have hit:=Cr_force_cover_d.truth_l CW cov (Levy.poset Z s.low) s.gen s.j.map s.ground x xr
  refine ⟨β,p,κ,Q,L,μ,Y,F,T,S,βl,βp,pack,μl,pair,?_⟩
  rcases hit with ⟨b,bf,br,bx⟩|⟨b,bf,br,bx⟩
  · exact ⟨b,bf,.inl br,bx⟩
  · exact ⟨b,bf,.inr br,bx⟩

#print axioms vp_fixed_probe_stage_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
