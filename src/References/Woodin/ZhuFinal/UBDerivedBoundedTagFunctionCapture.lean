import UBDerivedBoundedFunctionCapture
import UBDerivedHCCaptureCounted
import UBDerivedHomStageReals
import ColumnHCCounted
import ColumnHCCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X M:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)(ZM:M.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5000000

include CW ZX ZM in
/-- A bounded-ordinal-valued branch from any bounded collapse quotient
has a literal old-model preimage. No uniform enumeration of the
symmetric real union, or choice inside the inverse Prikry extension. -/
theorem vp_bounded_tag_function_capture (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ)
    (high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (a:FullMap M X){ω Rm:M.Domain}(real:Baire_d (kp_pair_l (ZF.modelsKP ZM)) ω Rm)
    (bounded:∀x,X.mem x (a.map Rm)↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage){μ Y:W.Domain}(ml:W.mem μ lam)
    {b:s.model.Domain}(bf:s.model.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) b (s.j.map w) (s.j.map Y))
    (bound:∀n p,Rd_entry_d n p b→∃i v α β,KPair_d s.model p i v∧KPair_d s.model v α β∧
      s.model.mem i (s.j.map w)∧s.model.mem α (s.j.map μ)∧s.model.mem β (s.j.map μ)):
    ∃b₀,HCActual (M:=M) ω b₀∧a.map b₀=r.map (s.i.map b) := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  obtain ⟨δ,δl,aδ,wδ,_,_⟩:=cof s.α s.lt
  obtain ⟨κ,κl,δκ,mκ,wκ,rκ,sκ⟩ : ∃κ,W.mem κ lam∧W.mem δ κ∧W.mem μ κ∧W.mem w κ∧W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ := by
    rcases KP.ordinal_trichotomy_l K (ol.mem δl) (ol.mem ml) with eq|lt|gt
    · obtain ⟨κ,kl,dk,wk,rk,sk⟩:=cof δ δl
      exact ⟨κ,kl,dk,eq ▸ dk,wk,rk,sk⟩
    · obtain ⟨κ,kl,mk,wk,rk,sk⟩:=cof μ ml
      exact ⟨κ,kl,(ol.mem kl).transitive μ mk δ lt,mk,wk,rk,sk⟩
    · obtain ⟨κ,kl,dk,wk,rk,sk⟩:=cof δ δl
      exact ⟨κ,kl,dk,(ol.mem kl).transitive δ dk μ gt,wk,rk,sk⟩
  obtain ⟨γ,oγ,sg⟩ :=KP.ordinal_successor_l K (ol.mem κl)
  obtain ⟨χ,χl,κχ,_,_,_⟩:=cof κ κl
  have γl:W.mem γ lam:= by
    rcases KP.ordinal_trichotomy_l K oγ (ol.mem χl) with eq|lt|gt
    · exact eq ▸ χl
    · exact ol.transitive χ χl γ lt
    · rcases (sg _).mp gt with h|eq
      · exact (KP.mem_irrefl_d K κ ((ol.mem κl).transitive χ h κ κχ)).elim
      · exact (KP.mem_irrefl_d K κ ((Z.1.eq_of_same_members χ κ eq) ▸ κχ)).elim
  obtain ⟨t,eq⟩:=ordinary_hc_stage_exists_at CW e high gen eg hw ol γl
  have st:W.MemberSubset s.α t.α:=fun x hx=>eq.symm ▸ (sg x).mpr
    (.inl ((ol.mem κl).transitive δ δκ x ((ol.mem δl).transitive s.α aδ x hx)))
  obtain ⟨h,hn⟩:=same_names_between s t ol hw st
  let ZS:=ZFC.models_zf_l s.zfc
  let ZT:=ZFC.models_zf_l t.zfc
  let KT:=ZF.modelsKP ZT
  let JT:=kp_pair_l KT
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨inj,ji⟩:=ordinary_last_coordinate_countable_zhu CW t.low hw (eq.symm ▸ oγ) (eq.symm ▸ sg)
    ⟨z,(ol.mem κl).transitive w wκ z zw⟩ t.gen t.j t.ground
  have wT:=image_omega_kp_l t.j.map t.j.inj t.j.full Z KT hw
  have oκT: t.model.IsOrdinal (t.j.map κ):=(KP.kp_ord_image_l K KT t.j.map t.j.inj t.j.full).mp (ol.mem κl)
  have bT:t.model.IsSetFunctionFromTo JT (h.map b) (t.j.map w) (t.j.map Y) := by
    simpa only [JT,kp_pair_l,hn.1] using image_function_l (hEN:=ZT.1) (hPN:=KP.exists_pair KT) h.map h.inj h.full bf
  have hc:HCActual (M:=t.model) (t.j.map w) (h.map b) := by
    apply hc_actual_function t.zfc wT (ZF.exists_inclusionInjection ZT JT (fun _ h=>h)) bT
    · exact fun n nw=>hc_nat t.zfc wT nw
    · intro n p np
      obtain ⟨n₀,p₀,np₀,ne,pe⟩:=image_entry_pull_l (ZF.modelsKP ZS) ZT.1 h.map h.inj h.full np
      obtain ⟨i,v,α,β,pair,qpair,iw,am,bm⟩:=bound n₀ p₀ np₀
      have ordsmall {γ:t.model.Domain} (gm:t.model.mem γ (t.j.map μ)):HCActual (M:=t.model) (t.j.map w) γ:=
        ⟨t.j.map κ,inj,oκT.transitive,oκT.transitive _ (t.j.mem.mpr mκ) _ gm,
          fn0_of_function_l KT ji.1,fun u _ v _ q _ uq vq=>ji.2 u v q uq vq⟩
      have hcα:=ordsmall (hn.1 μ ▸ h.mem.mpr am)
      have hcβ:=ordsmall (hn.1 μ ▸ h.mem.mpr bm)
      have hcV:=hc_actual_pair t.zfc wT hcα hcβ (image_kpair_l h.map h.full qpair)
      exact pe ▸ hc_actual_pair t.zfc wT (hc_nat t.zfc wT (hn.1 w ▸ h.mem.mpr iw)) hcV
        (image_kpair_l h.map h.full pair)
  have capture x (xr:Fn0_d (t.j.map w) (t.j.map w) x):∃c,a.map c=r.map (t.i.map x) := by
    have bd:=vp_stage_real_is_bounded CW ZX j e hw ol high gen eg r rg t xr
    obtain ⟨c,_,eq⟩:=(a.full Rm _).mp ((bounded _).mpr bd)
    exact ⟨c,eq⟩
  obtain ⟨b₀,bhc,be⟩:=vp_hc_ground_reals_capture_counted ZT ZM ZX (t.i.composed r) a wT real.1 capture hc
  obtain ⟨D,dp⟩:=ZF.exists_cartesianProduct Z J w Y
  have box:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full dp
  have same:=maps_on_checked_subsets s t ZE h hn.1 (B:=D) (fun u ub=>by
    obtain ⟨i,k,pair⟩:=bf.1.1 u ub
    exact (box u).mpr ⟨i,bf.input_mem_of_pairMember ⟨u,pair,ub⟩,k,bf.output_mem_of_pairMember ⟨u,pair,ub⟩,pair⟩)
  exact ⟨b₀,bhc,be.trans (congrArg r.map same)⟩
#print axioms vp_bounded_tag_function_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka
