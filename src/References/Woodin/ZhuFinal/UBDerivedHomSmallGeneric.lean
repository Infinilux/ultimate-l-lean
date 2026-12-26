import UBDerivedLevyCommonTree
import UBDerivedHomCoordinate
import UltimateL_WoodinHomStarUnion
import ColumnRelativeGeneric
import ColumnActualCheck
import UBDerivedLevyHartogs
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000

include CW in
private theorem vp_small_levy_bound {w α κ P R K:W.Domain}
    (hw:W.IsOmega w)(wk:W.mem w κ)(ak:W.mem α κ)
    (reg:W.IsRegularCardinal I κ)(sl:W.IsStrongLimitCardinal I κ)
    (low:Levy Z w α K P R):
    ∃ μ,W.mem μ κ∧W.CardinalLessOrEqual I P μ:=by
  obtain ⟨V,rank⟩:=ZF.v_exists_l I Z reg.isCardinal.1
  have wV:=ZF.v_ordinal_mem_l I Z rank wk
  have aV:=ZF.v_ordinal_mem_l I Z rank ak
  have kV:=ZF.v_product_mem_l I Z rank reg.isLimitOrdinal aV wV low.positions
  obtain ⟨X,cart⟩:=ZF.exists_cartesianProduct Z I K α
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

variable {w lam K P R:W.Domain} {G:W.Domain→Prop}
local_alias "E" => extension_l W Z P R P G
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e

include CW in
/-- For the actual fixed collapse, every small forcing in a true bounded stage has a genuine
    generic through each named condition already in some later bounded stage.
    Cofinal ground inaccessibles suffice; no regularity at the common supremum. -/
theorem vp_native_small_generic_after (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a)) (s:Stage)
    {Q L p:s.model.Domain}
    (O:Cond_order_d s.model Q L Q)
    (small:s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam))
    (hp:s.model.mem p Q):
    ∃ t:Stage, W.MemberSubset s.α t.α∧∃ f:FullMap s.model t.model,
      SameStageNames s t f∧∃ H:t.model.Domain,
      t.model.MemberSubset H (f.map Q)∧t.model.mem (f.map p) H∧
      Generic_d s.model Q L Q (fun q=>t.model.mem (f.map q) H) :=by
  let CS:=s.zfc
  let ZS:=ZFC.models_zf_l CS
  let J:=kp_pair_l (ZF.modelsKP ZS)
  have ordS:(s.model).IsOrdinal (s.j.map lam):=
    (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZS) s.j.map s.j.inj s.j.full).mp ol
  obtain ⟨a,al,size⟩:=ZF.ordinal_small_bound_l J ZS ordS small
  obtain ⟨β,βl,rfl⟩:=(s.j.full lam a).mp al
  obtain ⟨δ,δl,αδ,βδ,wδ,rδ,sδ⟩ :
      ∃δ,W.mem δ lam∧W.mem s.α δ∧W.mem β δ∧W.mem w δ∧
        W.IsRegularCardinal I δ∧W.IsStrongLimitCardinal I δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ol.mem s.lt) (ol.mem βl) with eq|lt|gt
    · obtain ⟨δ,δl,βδ,wδ,rδ,sδ⟩:=cof β βl
      exact ⟨δ,δl,eq.symm ▸ βδ,βδ,wδ,rδ,sδ⟩
    · obtain ⟨δ,δl,βδ,wδ,rδ,sδ⟩:=cof β βl
      exact ⟨δ,δl,(ol.mem δl).transitive β βδ s.α lt,βδ,wδ,rδ,sδ⟩
    · obtain ⟨δ,δl,αδ,wδ,rδ,sδ⟩:=cof s.α s.lt
      exact ⟨δ,δl,αδ,(ol.mem δl).transitive s.α αδ β gt,wδ,rδ,sδ⟩
  obtain ⟨μ,μδ,sz⟩:=vp_small_levy_bound CW hw wδ αδ rδ sδ s.low
  obtain ⟨b,bg⟩:=s.gen.inhabited
  have ck a t (ct:Check_d W b a t):Qval_d W s.P₀ s.R₀ s.P₀ (fun p=>W.mem p s.P₀∧G p) t (s.j.map a):=by
    obtain ⟨v,vq⟩:=name_value_l (R:=s.R₀) (z:=s.P₀)
      (U:=fun p=>W.mem p s.P₀∧G p)
      (check_name_l W (check_range_l W Z) (s.gen.proper b bg).1 ct)
    exact ((s.ground a).unique_l (Levy.poset Z s.low) Z s.gen ⟨b,t,bg,ct,vq⟩).symm ▸ vq
  obtain ⟨regS,slS⟩:=small_inaccessible_l CW hw wδ sz μδ rδ sδ (Levy.poset Z s.low)
    s.gen bg s.j.map s.j.inj s.j.full ck
  have hwS:=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  obtain ⟨D,read⟩:=dense_family_l ZS Q L Q
  have qD:s.model.mem Q D:=(read Q).mpr
    ⟨fun q hq=>⟨hq,fun eq=>KP.mem_irrefl_d (ZF.modelsKP ZS) Q (eq ▸ hq)⟩,
      fun q hq ne=>⟨q,below_refl_l O hq ne,hq⟩⟩
  obtain ⟨V,pow⟩:=ZF.exists_powerSet ZS (s.j.map β)
  have ds:=dense_family_bound_l ZS (fun A hA=>(read A).mp hA) pow size
  obtain ⟨ξ,ξδ,vi⟩:=ZF.ordinal_small_bound_l J ZS regS.isCardinal.1 (slS.2 _ (s.j.mem.mpr βδ) V pow)
  obtain ⟨ξ₀,ξ₀δ,rfl⟩:=(s.j.full δ ξ).mp ξδ
  obtain ⟨i,ii⟩:=ds
  obtain ⟨j,jj⟩:=vi
  obtain ⟨l,li⟩:=ZF.exists_inclusionInjection ZS J (regS.isCardinal.1.transitive.memberSubset (s.j.mem.mpr ξ₀δ))
  obtain ⟨h,hi⟩:=ZF.exists_compositionInjection ZS J ii jj
  obtain ⟨f,fi⟩:=ZF.exists_compositionInjection ZS J hi li
  have boundS:s.model.CardinalLessOrEqual J D (s.j.map δ):=⟨f,fi⟩
  obtain ⟨γ,oγ,sg⟩:=KP.ordinal_successor_l (ZF.modelsKP Z) (ol.mem δl)
  obtain ⟨χ,χl,δχ,_,_,_⟩:=cof δ δl
  have γl:W.mem γ lam:=by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oγ (ol.mem χl) with eq|lt|gt
    · exact eq ▸ χl
    · exact ol.transitive χ χl γ lt
    · rcases (sg _).mp gt with h|eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ ((ol.mem δl).transitive χ h δ δχ)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ ((Z.1.eq_of_same_members χ δ eq) ▸ δχ)).elim
  obtain ⟨t,eq⟩:=ordinary_hc_stage_exists_at CW e high gen eg hw ol γl
  have st:W.MemberSubset s.α t.α:=fun a ha=>eq.symm ▸
    (sg a).mpr (.inl ((ol.mem δl).transitive s.α αδ a ha))
  obtain ⟨k,names⟩:=same_names_between s t ol hw st
  let ZT:=ZFC.models_zf_l t.zfc
  let JT:=kp_pair_l (ZF.modelsKP ZT)
  obtain ⟨z,_,zw⟩:=hw.1.1
  have counted:=ordinary_last_coordinate_countable_zhu CW t.low hw (eq.symm ▸ oγ) (eq.symm ▸ sg)
    ⟨z,(ol.mem δl).transitive w wδ z zw⟩ t.gen t.j t.ground
  obtain ⟨u,ui⟩:=boundS
  have sizeT:=image_injection_l (hEN:=ZT.1) (hPN:=KP.exists_pair (ZF.modelsKP ZT)) k.map k.inj k.full ui
  have sizeT':t.model.IsSetInjectionFromTo JT (k.map u) (k.map D) (t.j.map δ):=by
    simpa only [JT,kp_pair_l,names.1] using sizeT
  obtain ⟨v,vi⟩:=counted
  have countedD:=ZF.exists_compositionInjection ZT JT sizeT' vi
  obtain ⟨enum,ef,onto⟩:=vp_injection_nonempty_surj ZT countedD ⟨k.map Q,k.mem.mpr qD⟩
  have hwT:=image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP ZT) hw
  have dcT:=ZFC.dc_l JT t.zfc hwT
  obtain ⟨H,sub,pos,hg⟩:=relative_countable_dense_generic ZS ZT k hwT dcT O hp read ef onto
  exact ⟨t,st,k,names,H,sub,pos,hg⟩
#print axioms vp_native_small_generic_after
end UltimateL.HODSeat.RelativeDegree.Vopenka
