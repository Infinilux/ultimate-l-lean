import UBDerivedStageInnerMap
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
set_option maxHeartbeats 3500000

include CW in
/-- The bounded birth stage has the same actual λ cardinal and
cofinally many preserved inaccessible cutoffs below λ. Only small
forcing preservation is needed for the bounded probe argument. -/
theorem vp_birth_cofinal_cardinals (hw:W.IsOmega w)
    (inf:W.IsInfiniteCardinal I w lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (s:Stage) :
    let ZS:=ZFC.models_zf_l s.zfc
    let J:=kp_pair_l (ZF.modelsKP ZS)
    s.model.IsInfiniteCardinal J (s.j.map w) (s.j.map lam)∧
      ∀α,s.model.mem α (s.j.map lam)→∃κ,s.model.mem κ (s.j.map lam)∧
        s.model.mem α κ∧s.model.mem (s.j.map w) κ∧
        s.model.IsRegularCardinal J κ∧s.model.IsStrongLimitCardinal J κ := by
  intro ZS J
  have ol:=inf.1.1
  obtain ⟨b,bg⟩:=s.gen.inhabited
  have ck a t (ct:Check_d W b a t):Qval_d W s.P₀ s.R₀ s.P₀ (fun p=>W.mem p s.P₀∧G p) t (s.j.map a):=by
    obtain ⟨v,vq⟩:=name_value_l (R:=s.R₀) (z:=s.P₀) (U:=fun p=>W.mem p s.P₀∧G p)
      (check_name_l W (check_range_l W Z) (s.gen.proper b bg).1 ct)
    exact ((s.ground a).unique_l (Levy.poset Z s.low) Z s.gen ⟨b,t,bg,ct,vq⟩).symm ▸ vq
  obtain ⟨δ,δl,aδ,wδ,rδ,slδ⟩:=cof s.α s.lt
  obtain ⟨μ,mδ,sz⟩:=vp_probe_small_levy_bound CW hw wδ aδ rδ slδ s.low
  have wlam:=ol.transitive δ δl w wδ
  have card:=small_cardinal_l (Levy.poset Z s.low) CW s.gen hw wlam (ol.transitive δ δl μ mδ)
    sz bg s.j.map s.j.inj s.j.full ck inf.1
  obtain ⟨inj,ii⟩:=inf.2
  have infS:s.model.IsInfiniteCardinal J (s.j.map w) (s.j.map lam) :=
    ⟨card,s.j.map inj,image_injection_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full ii⟩
  refine ⟨infS,?_⟩
  intro α al
  obtain ⟨α₀,a₀l,rfl⟩:=(s.j.full lam α).mp al
  obtain ⟨κ,κl,sκ,aκ,wκ,rκ,slκ⟩ :
      ∃κ,W.mem κ lam∧W.mem s.α κ∧W.mem α₀ κ∧W.mem w κ∧W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ := by
    rcases KP.ordinal_trichotomy_l K (ol.mem s.lt) (ol.mem a₀l) with eq|lt|gt
    · obtain ⟨κ,kl,sk,wk,rk,slk⟩:=cof s.α s.lt
      exact ⟨κ,kl,sk,eq ▸ sk,wk,rk,slk⟩
    · obtain ⟨κ,kl,ak,wk,rk,slk⟩:=cof α₀ a₀l
      exact ⟨κ,kl,(ol.mem kl).transitive α₀ ak s.α lt,ak,wk,rk,slk⟩
    · obtain ⟨κ,kl,sk,wk,rk,slk⟩:=cof s.α s.lt
      exact ⟨κ,kl,sk,(ol.mem kl).transitive s.α sk α₀ gt,wk,rk,slk⟩
  obtain ⟨ν,nκ,size⟩:=vp_probe_small_levy_bound CW hw wκ sκ rκ slκ s.low
  obtain ⟨reg,strong⟩:=small_inaccessible_l CW hw wκ size nκ rκ slκ (Levy.poset Z s.low)
    s.gen bg s.j.map s.j.inj s.j.full ck
  exact ⟨s.j.map κ,s.j.mem.mpr κl,s.j.mem.mpr aκ,s.j.mem.mpr wκ,reg,strong⟩

#print axioms vp_birth_cofinal_cardinals
end UltimateL.HODSeat.RelativeDegree.Vopenka
