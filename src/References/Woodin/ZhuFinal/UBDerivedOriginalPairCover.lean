import UBDerivedPureSignStabilization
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
set_option maxHeartbeats 4000000

include CW in
theorem vp_original_pair_stage_cover (count:∃d:Nat→W.Domain,Function.Surjective d)
    {B Rw Ω Y F T S H D:W.Domain}(old:GroundPair Z w Rw B Ω Y F T S)
    (inf:W.IsInfiniteCardinal I w lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (comp:∀Q L,W.CardinalLess I Q lam→Cond_order_d W Q L Q→QComplements Q L w Y F T S)
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    (s:Stage){x:s.model.Domain}(xr:Fn0_d (s.j.map w) (s.j.map w) x):
    let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
    Tp_projection_d J (s.j.map w) (s.j.map w) (s.j.map Y) (s.j.map F) (s.j.map T) x∨
    Tp_projection_d J (s.j.map w) (s.j.map w) (s.j.map Y) (s.j.map F) (s.j.map S) x:=by
  have hw:=old.1.1
  obtain ⟨δ,δl,αδ,wδ,rδ,sδ⟩:=cof s.α s.lt
  obtain ⟨β,βδ,small⟩:=vp_probe_small_levy_bound CW hw wδ αδ rδ sδ s.low
  have βl:=inf.1.1.transitive δ δl β βδ
  obtain ⟨p,pD,βp⟩:=tab.2.2 β βl
  obtain ⟨κ,Q,L,μ,Y₀,F₀,T₀,S₀,pack,βκ,κl,card,space,order,μl,pair,comp'⟩:=read β p βp
  have OQ:Cond_order_d W Q L Q:=⟨fun a aq=>(order a a).mpr ⟨aq,aq,fun _ h=>h⟩,
    fun a b c aq _ cq ab bc=>(order a c).mpr ⟨aq,cq,fun x hx=>((order a b).mp ab).2.2 x (((order b c).mp bc).2.2 x hx)⟩,
    fun p _ pq=>(KP.mem_irrefl_d K Q ((order p Q).mp pq).2.1).elim⟩
  obtain ⟨j,ji⟩:=ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset βκ)
  obtain ⟨f,fi⟩:=small
  have size:=ZF.exists_compositionInjection Z I fi ji
  have kInf:W.IsInfiniteCardinal I w κ:=⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset card.2)⟩
  obtain ⟨id,idI⟩:=ZF.exists_identityBijection Z I κ
  obtain ⟨q,qi⟩:=ZF.fseq_bound_l I Z hw kInf ⟨id,idI.1⟩ space
  obtain ⟨l,li⟩:=ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset κl)
  have qless:W.CardinalLess I Q lam:=by
    refine ⟨ZF.exists_compositionInjection Z I qi li,?_⟩
    intro eq
    obtain ⟨f,fi⟩:=eq.symm Z I
    have inj:=ZF.exists_compositionInjection Z I fi.1 qi
    exact inf.1.2 κ κl ((ZF.equinumerous_of_cardinalLessOrEqual Z I inj ⟨l,li⟩).symm Z I)
  have cov:=force_cover_of_collapse CW count (Levy.poset Z s.low) hw card size space OQ order
    old.2.1 old.2.2.1 old.2.2.2.1 old.2.2.2.2.1
    (force_cover_of_complement Z OQ ((qComplements_iff Q L w Y F T S).mp (comp Q L qless OQ)))
  exact Cr_force_cover_d.truth_l CW cov (Levy.poset Z s.low) s.gen s.j.map s.ground x xr

#print axioms vp_original_pair_stage_cover
end UltimateL.HODSeat.RelativeDegree.Vopenka
