import UBDerivedBoundedTagFunctionCapture
import UBDerivedBoundedProbeHit
import ColumnCountedQTruthTable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X M:Structure.{0}} (CW:W.Models ZFC) (ZX:X.Models ZF) (ZM:M.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 6500000

include CW ZX ZM in
/-- The generic filter of the given arbitrary bounded birth stage,
as an actual set, is in the original same-real model. This is not
obtained by assuming the entire auxiliary forcing adds no reals:
one later bounded collapse gives an actual HC certificate for this
one filter, and its rooted real code is a literal old real. -/
theorem vp_bounded_stage_filter_old
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ)
    (high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (a:FullMap M X){ω Rm:M.Domain}
    (real:Baire_d (kp_pair_l (ZF.modelsKP ZM)) ω Rm)
    (bounded:∀x,X.mem x (a.map Rm)↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage) :
    ∃ H₀ Hs,HCActual (M:=M) ω H₀∧a.map H₀=r.map (s.i.map Hs)∧
      s.model.MemberSubset Hs (s.j.map s.P₀)∧
      ∀p,s.model.mem (s.j.map p) Hs↔W.mem p s.P₀∧G p := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  let ZS := ZFC.models_zf_l s.zfc
  obtain ⟨Hs,hs,_⟩ := s.gen.value_set_l Z (Levy.poset Z s.low) s.j.map s.ground
  have hsub : s.model.MemberSubset Hs (s.j.map s.P₀) := by
    intro x xh
    obtain ⟨p,pg,rfl⟩ := (hs x).mp xh
    exact s.j.mem.mpr (s.gen.proper p pg).1
  have hr p : s.model.mem (s.j.map p) Hs↔W.mem p s.P₀∧G p :=
    (hs (s.j.map p)).trans ⟨fun ⟨q,gq,eq⟩=>s.j.inj eq ▸ gq,fun h=>⟨p,h,rfl⟩⟩
  obtain ⟨δ,δl,aδ,wδ,rδ,slδ⟩ := cof s.α s.lt
  obtain ⟨V,vV⟩ := ZF.v_exists_l J Z rδ.isCardinal.1
  have wV := ZF.v_ordinal_mem_l J Z vV wδ
  have aV := ZF.v_ordinal_mem_l J Z vV aδ
  have kV := ZF.v_product_mem_l J Z vV rδ.isLimitOrdinal aV wV s.low.positions
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct Z J s.K₀ s.α
  have DV := ZF.v_product_mem_l J Z vV rδ.isLimitOrdinal kV aV dp
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z D
  have qV := v_power_mem_l J vV rδ.isLimitOrdinal DV pow
  have pV : W.mem s.P₀ V := v_subset_mem_l J vV qV (show W.MemberSubset s.P₀ Q from by
    intro p pp
    have fn := ((s.low.conditions p).mp pp).1.1
    apply (pow p).mpr
    intro u up
    obtain ⟨i,y,pair⟩ := fn.1.1 u up
    obtain ⟨ic,yc⟩ := fn.2 i y ⟨u,pair,up⟩
    exact (dp u).mpr ⟨i,ic,y,yc,pair⟩)
  obtain ⟨κ,κl,δκ,wκ,rκ,slκ⟩ := cof δ δl
  obtain ⟨V',vV'⟩ := ZF.v_exists_l J Z rκ.isCardinal.1
  have VV' := ZF.v_mem_l J Z vV vV' δκ
  obtain ⟨μ,mκ,F,fj⟩ := ZFC.inaccessible_member_small_l CW hw wκ rκ slκ vV' VV'
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J ((ol.mem κl).transitive.memberSubset mκ)
  obtain ⟨F',fj'⟩ := ZF.exists_compositionInjection Z J fj ii
  obtain ⟨γ,oγ,sg⟩ := KP.ordinal_successor_l K (ol.mem κl)
  obtain ⟨χ,χl,κχ,_,_,_⟩ := cof κ κl
  have γl : W.mem γ lam := by
    rcases KP.ordinal_trichotomy_l K oγ (ol.mem χl) with eq|lt|gt
    · exact eq ▸ χl
    · exact ol.transitive χ χl γ lt
    · rcases (sg _).mp gt with h|eq
      · exact (KP.mem_irrefl_d K κ ((ol.mem κl).transitive χ h κ κχ)).elim
      · exact (KP.mem_irrefl_d K κ ((Z.1.eq_of_same_members χ κ eq) ▸ κχ)).elim
  obtain ⟨t,te⟩ := ordinary_hc_stage_exists_at CW e high gen eg hw ol γl
  have st : W.MemberSubset s.α t.α := fun u ua=>te.symm ▸ (sg u).mpr
    (.inl ((ol.mem κl).transitive δ δκ u ((ol.mem δl).transitive s.α aδ u ua)))
  obtain ⟨h,hn⟩ := same_names_between s t ol hw st
  let ZT := ZFC.models_zf_l t.zfc
  let KT := ZF.modelsKP ZT
  let JT := kp_pair_l KT
  have wt := image_omega_kp_l t.j.map t.j.inj t.j.full Z KT hw
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨b,bi⟩ := ordinary_last_coordinate_countable_zhu CW t.low hw (te.symm ▸ oγ) (te.symm ▸ sg)
    ⟨z,(ol.mem κl).transitive w wκ z zw⟩ t.gen t.j t.ground
  have inj₀ : t.model.IsSetInjectionFromTo JT (t.j.map F') (t.j.map V) (t.j.map κ) :=
    image_injection_l (hEN:=ZT.1) (hPN:=KP.exists_pair KT) t.j.map t.j.inj t.j.full fj'
  obtain ⟨jV,jVi⟩ := ZF.exists_compositionInjection ZT JT inj₀ bi
  have vtr := image_transitive_l t.j.map t.j.full (v_transitive_l J vV)
  have hPt : t.model.MemberSubset (h.map Hs) (t.j.map s.P₀) :=
    hn.1 s.P₀ ▸ (image_subset_iff_l h.map h.inj h.full).mpr hsub
  have hV : t.model.MemberSubset (h.map Hs) (t.j.map V) :=
    fun u uh=>vtr (t.j.map s.P₀) (t.j.mem.mpr pV) u (hPt u uh)
  obtain ⟨i,iI⟩ := ZF.exists_inclusionInjection ZT JT hV
  have countH := ZF.exists_compositionInjection ZT JT iI jVi
  have hc : HCActual (M:=t.model) (t.j.map w) (h.map Hs) :=
    counted_set_of_hc ZT wt (ZFC.dc_l JT t.zfc wt) countH (fun u uh=>
      ⟨t.j.map V,jV,vtr,hV u uh,fn0_of_function_l KT jVi.1,
        fun x _ y _ q _ xq yq=>jVi.2 x y q xq yq⟩)
  have capture x (xr:Fn0_d (t.j.map w) (t.j.map w) x) : ∃ c,a.map c=r.map (t.i.map x) := by
    have bd:=vp_stage_real_is_bounded CW ZX j e hw ol high gen eg r rg t xr
    obtain ⟨c,_,eq⟩:=(a.full Rm _).mp ((bounded _).mpr bd)
    exact ⟨c,eq⟩
  obtain ⟨H₀,hc₀,eq₀⟩ := vp_hc_ground_reals_capture_counted ZT ZM ZX (t.i.composed r) a wt real.1 capture hc
  have same := maps_on_checked_subsets s t ZE h hn.1 (B:=s.P₀) hsub
  exact ⟨H₀,Hs,hc₀,eq₀.trans (congrArg r.map same),hsub,hr⟩

#print axioms vp_bounded_stage_filter_old
end UltimateL.HODSeat.RelativeDegree.Vopenka
