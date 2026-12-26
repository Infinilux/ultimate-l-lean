import UBDerivedBoundedProbeHit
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
theorem vp_fixed_probe_small_generic_hit (count:∃d:Nat→W.Domain,Function.Surjective d)
    {B Rw H D:W.Domain} (hw:W.IsOmega w)
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    {P₀ R₀:W.Domain} {g:W.Domain→Prop}
    (O:Cond_order_d W P₀ R₀ P₀)(gg:Generic_d W P₀ R₀ P₀ g)
    (small:∃β,W.mem β lam∧W.CardinalLessOrEqual I P₀ β)
    (k:FullMap W (extension_l W Z P₀ R₀ P₀ g))
    (kg:∀a,Gval_d W P₀ R₀ P₀ g a (k.map a))
    {x:(extension_l W Z P₀ R₀ P₀ g).Domain} (xr:Fn0_d (k.map w) (k.map w) x):
    ∃ α p κ Q L μ Y F T S,W.mem α lam∧Rd_entry_d α p H∧
      VpProbePacket (M:=W) p κ Q L μ Y F T S∧W.mem μ lam∧GroundPair Z w Rw B μ Y F T S∧
      let J:=kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gg))
      ∃ b,(extension_l W Z P₀ R₀ P₀ g).IsSetFunctionFromTo J b (k.map w) (k.map Y)∧
        (Branch_d (k.map F) (k.map T) b∨Branch_d (k.map F) (k.map S) b)∧
        (extension_l W Z P₀ R₀ P₀ g).IsLeftFunctionProjection J x b (k.map w) (k.map w) :=by
  obtain ⟨β,βl,small⟩:=small
  obtain ⟨p,pD,βp⟩:=tab.2.2 β βl
  obtain ⟨κ,Q,L,μ,Y,F,T,S,pack,βκ,κl,card,space,order,μl,pair,comp⟩:=read β p βp
  have OQ:Cond_order_d W Q L Q:=⟨fun a aq=>(order a a).mpr ⟨aq,aq,fun _ h=>h⟩,
    fun a b c aq _ cq ab bc=>(order a c).mpr ⟨aq,cq,fun x hx=>((order a b).mp ab).2.2 x (((order b c).mp bc).2.2 x hx)⟩,
    fun p _ pq=>(KP.mem_irrefl_d K Q ((order p Q).mp pq).2.1).elim⟩
  obtain ⟨j,ji⟩:=ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset βκ)
  obtain ⟨f,fi⟩:=small
  have size:=ZF.exists_compositionInjection Z I fi ji
  have cov:=force_cover_of_collapse CW count O hw card size space OQ order
    pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1
    (force_cover_of_complement Z OQ ((qComplements_iff Q L w Y F T S).mp comp))
  have hit:=Cr_force_cover_d.truth_l CW cov O gg k.map kg x xr
  refine ⟨β,p,κ,Q,L,μ,Y,F,T,S,βl,βp,pack,μl,pair,?_⟩
  rcases hit with ⟨b,bf,br,bx⟩|⟨b,bf,br,bx⟩
  · exact ⟨b,bf,.inl br,bx⟩
  · exact ⟨b,bf,.inr br,bx⟩

#print axioms vp_fixed_probe_small_generic_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
