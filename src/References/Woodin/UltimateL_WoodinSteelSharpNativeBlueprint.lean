import UltimateL_WoodinSteelSharpThetaCapture
import UltimateL_WoodinSteelSharpNativeStage
import UltimateL_WoodinSteelSharpMeasuredTypes
import YesMetaZFC.Model.SetTheory.EM.BlueprintImage

/-! An actual full-language marked indiscernible diagram in the AD-side comparison.
The measured set of ordinals is not assumed to be a set of the inner model. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (D : M.Models ZFDC) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "Z" => ZFDC.models_zf_l D
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 4400000 in
theorem measured_named_blueprint {w R B gg θ κ c X u L : N.Domain}
    (real : Baire_d J w R) (gf : N.IsSetFunctionFromTo J gg R B)
    (go : N.IsSetSurjectiveOnto J gg R B) (th : Theta J R θ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) (src : Smdl_d J c X L)
    (rx : N.MemberSubset B X) (ux : N.mem u X) (kx : N.MemberSubset κ X) :
    ∃ U H g C Q S P T B' A F Y, Nm_measure_d (M:=M) (e.map κ) U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I g (e.map κ) H ∧ M.IsIncreasingOrdinalSequence I g (e.map κ) ∧
      Mc_indiscernible_d I (e.map w) (e.map c) (e.map X) (e.map B) (e.map u) H ∧
      Mc_family_d K (e.map w) (e.map κ) (e.map c) (e.map X) (e.map B) (e.map u) C Q S P T B' A F ∧
      Bp_set_d I (e.map w) (e.map c) (e.map X) (e.map B) (e.map u) H B' Y := by
  have hw := image_omega_kp_l e.map e.inj e.full W K real.1
  obtain ⟨C₀,codes⟩ := scode_exists_l J W real.1
  obtain ⟨U,H,g,mu,hU,gf,gi,keep⟩ := measurable_named_stage_types W D e real gf go th ad minimum tk meas c X u
  obtain ⟨C,Q,S,P,T,B',A,F,family⟩ := mc_family_exists_l Z hw (e.map κ) (e.map c) (e.map X) (e.map B) (e.map u)
  obtain ⟨Y,bp⟩ := bp_exists_l I Z (e.map w) (e.map c) (e.map X) (e.map B) (e.map u) H B'
  refine ⟨U,H,g,C,Q,S,P,T,B',A,F,Y,mu,hU,gf,gi,?_,family,bp⟩
  intro a l V z n m p s t ha hn hm hp hs ht si ti
  have codes' := image_scode_l e.map e.inj e.full W Z real.1 hw codes
  obtain ⟨a₀,ac,rfl⟩ := (e.full C₀ a).mp ((codes' a).mpr ⟨l,V,z,ha⟩)
  obtain ⟨l₀,V₀,z₀,code⟩ := (codes a₀).mp ac
  obtain ⟨n₀,nw,rfl⟩ := (e.full w n).mp hn
  obtain ⟨m₀,p₀,mw,pF,_,rfl⟩ := image_finite_function_pull_l W Z e.map e.inj e.full real.1 hw hm (fn0_function_l K hp)
  obtain ⟨s₀,t₀,rfl,rfl,same⟩ := keep n₀ nw s t hs ht si ti
  have sub := mu.ultra.1.1 H hU
  have read {v : N.Domain} (hf : Fn0_d (e.map n₀) H (e.map v)) :=
    image_mc_truth_l W Z e.map e.inj e.full real.1 hw src rx ux nw mw pF
      ((fn0_function_l K₀ ((image_fn0_weak_iff_l K₀ Z.1 e.map e.inj e.full).mpr
        (hf.mono_target_l sub))).mono_target_l J kx) code
  exact (read hs).symm.trans ((same a₀ l₀ V₀ z₀ m₀ p₀ code mw (fn0_of_function_l K₀ pF)).trans (read ht))

set_option maxHeartbeats 4400000 in
theorem measured_real_blueprint {w R θ κ c X u L : N.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) (src : Smdl_d J c X L)
    (rx : N.MemberSubset R X) (ux : N.mem u X) (kx : N.MemberSubset κ X) :
    ∃ U H g C Q S P T B A F Y, Nm_measure_d (M:=M) (e.map κ) U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I g (e.map κ) H ∧ M.IsIncreasingOrdinalSequence I g (e.map κ) ∧
      Mc_indiscernible_d I (e.map w) (e.map c) (e.map X) (e.map R) (e.map u) H ∧
      Mc_family_d K (e.map w) (e.map κ) (e.map c) (e.map X) (e.map R) (e.map u) C Q S P T B A F ∧
      Bp_set_d I (e.map w) (e.map c) (e.map X) (e.map R) (e.map u) H B Y := by
  obtainₛ f,id := ⟪idₛ(R)⟫ using J
  exact measured_named_blueprint W D e real id.1.1 id.2 th ad minimum tk meas src rx ux kx

set_option maxHeartbeats 4200000 in
theorem measured_marked_native_blueprint {w R C S θ κ : N.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (rangeS : ∀ y, La_d (M:=M) (e.map S) y ↔ ∃ x,e.map x=y)
    (th : Theta J R θ) (ad : AD_d J) (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) :
    ∃ X c L, Relative.Ja_value_d S κ X ∧ (∀ B, N.MemberSubset B R → N.mem B X) ∧
      (∃ nx : Nonempty {x // N.mem x X}, (rt_model_l X nx).Models ZF) ∧ Smem_d J c X L ∧
      ∃ U H g Cf Q Wd P T B A F Y, Nm_measure_d (M:=M) (e.map κ) U ∧ M.mem H U ∧
        M.IsSetBijectionFromTo I g (e.map κ) H ∧ M.IsIncreasingOrdinalSequence I g (e.map κ) ∧
        Mc_indiscernible_d I (e.map w) (e.map c) (e.map X) (e.map R) (e.map C) H ∧
        Mc_family_d K (e.map w) (e.map κ) (e.map c) (e.map X) (e.map R) (e.map C) Cf Q Wd P T B A F ∧
        Bp_set_d I (e.map w) (e.map c) (e.map X) (e.map R) (e.map C) H B Y := by
  have ok := KP.kp_cardinal_reflect_l K₀ K e.map e.inj e.full meas.1
  obtain ⟨w',_,hw,wκ,_⟩ := meas.2
  obtain rfl := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K real.1)
  obtain ⟨U₀,ultra,np,cc,_⟩ := measurable_normal_l I D meas
  obtain ⟨_,X,_,_,_,lev,cut,nx,zX,_⟩ := measured_marked_native_stage W Z e real cr seed whole rangeS th
    ok.1 ad minimum tk (e.mem.mp wκ) (ZFDC.dc_l D hw) ultra np cc
  have all := native_real_in_stage_above_theta W real cr seed whole th (ok.1.transitive.memberSubset tk) lev
  have cx := all C cr
  have rx := all R (fun _ h => h)
  have tr := ja_transitive_l S (ZF.models_kpi_l W) seed.transitive lev
  obtain ⟨c,L,src,rel⟩ := smdl_membership_l J W (X:=X) ⟨C,cx⟩
  exact ⟨X,c,L,lev,all,⟨nx,zX⟩,⟨src,rel⟩,measured_real_blueprint W D e real th ad minimum tk meas
    src (tr R rx) cx (fun a ak => ((cut a).mp ak).1)⟩

#print axioms measured_real_blueprint
#print axioms measured_marked_native_blueprint
end UltimateL.Intro.RankMarker.SteelCaseTwo
