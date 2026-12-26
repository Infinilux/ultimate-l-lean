import UBDerivedPrefixTable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2500000

section
variable {E : Structure.{0}}
set_predicate VpAuxState / vp_aux_state_m (ω F p) in E using (Extensional E) :=
  ⟪∃ n ∈ ω, ∃ H t C S D b, kpair0_sat_l(p,n,H) ∧ rd_entry0_sat_l(n,t,F) ∧
    kpair0_sat_l(t,C,b) ∧ kpair0_sat_l(b,S,D) ∧ gset_sat_l(C,S,C,D,H)⟫


end

include ZW ZE in
theorem vp_fp_le_image (e : FullMap W E) {p q : W.Domain} :
    Fp_le_d J p q↔Fp_le_d I (e.map p) (e.map q) := by
  have ent a b f := image_entry_iff_l e.map e.inj e.full (KP.exists_pair KW) ZE.1 a b f
  constructor
  · intro h i s is
    obtain ⟨i₀,s₀,qis,rfl,rfl⟩ := image_entry_pull_l KW ZE.1 e.map e.inj e.full is
    obtain ⟨t,it,st⟩ := h i₀ s₀ qis
    exact ⟨e.map t,(ent i₀ t p).mp it,(image_subset_iff_l e.map e.inj e.full).mpr st⟩
  · intro h i s is
    obtain ⟨t,it,st⟩ := h (e.map i) (e.map s) ((ent i s q).mp is)
    obtain ⟨i₀,t₀,it₀,eq,rfl⟩ := image_entry_pull_l KW ZE.1 e.map e.inj e.full it
    obtain rfl := e.inj eq
    exact ⟨t₀,it₀,(image_subset_iff_l e.map e.inj e.full).mp st⟩

include ZW ZE in
/-- Exact actual reading of a state via the original HOD row table.
Only the finite row is used; the eventual HOD predicate need not be
preserved by the auxiliary forcing. -/
theorem vp_aux_state_read (e : FullMap W E) {ω A P L F B : W.Domain} {p : E.Domain}
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J F ω B)
    (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t) :
    VpAuxState (e.map ω) (e.map F) p ↔
      ∃ n H C S,W.mem n ω∧KPair_d E p (e.map n) H∧Fp_prefix_d ZW ω A n C S∧
        E.MemberSubset H (e.map C)∧Generic_d W C S C (fun q=>E.mem (e.map q) H) := by
  -- Keep the existing public parameter for compatibility.
  have _ := prod
  constructor
  · rintro ⟨n,nw,H,t,C,S,D,b,pt,nt,tc,bsd,gset⟩
    obtain ⟨n₀,tn,nt₀,en,et⟩ := image_entry_pull_l KW ZE.1 e.map e.inj e.full nt
    subst n t
    obtain ⟨C₀,S₀,D₀,b₀,tc₀,bsd₀,stage,family⟩ := rows n₀ tn nt₀
    have tc' := image_kpair_l e.map e.full tc₀
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E tc tc'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E bsd (image_kpair_l e.map e.full bsd₀)
    exact ⟨n₀,H,C₀,S₀,e.mem.mp nw,pt,stage,fun q qh=>(gset.proper q qh).1,
      gset.ground_global_l ZW ZE.1 e.map e.inj e.full (stage.order_l ZW) (fun D dD=>(family D).mpr dD)⟩
  · rintro ⟨n,H,C,S,hn,pt,stage,sub,gen⟩
    obtain ⟨t,tB,nt⟩ := table.2.2 n hn
    obtain ⟨C₀,S₀,D,b,tc,bsd,stage₀,family⟩ := rows n t nt
    have cEq : C=C₀ := ZW.1.eq_of_same_members _ _ fun p=>(stage.conditions p).trans (stage₀.conditions p).symm
    subst C₀
    have rel p q : Entry_d W p q S↔Entry_d W p q S₀ := (stage.order p q).trans (stage₀.order p q).symm
    have g' := vp_generic_order_congr gen (fun p q _ _=>rel p q)
    have gset := image_gset_l ZW ZE.1 e.map e.inj e.full (𝒟:=D) g' (H:=H) (fun x=>⟨fun h=>by
      obtain ⟨q,qC,rfl⟩ := (e.full C x).mp (sub x h)
      exact ⟨q,h,rfl⟩,fun ⟨q,h,eq⟩=>eq ▸ h⟩)
    exact ⟨e.map n,e.mem.mpr hn,H,e.map t,e.map C,e.map S₀,e.map D,e.map b,pt,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair KW) ZE.1 n t F).mp nt,
      image_kpair_l e.map e.full tc,image_kpair_l e.map e.full bsd,gset⟩

#print axioms vp_fp_le_image
#print axioms vp_aux_state_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
