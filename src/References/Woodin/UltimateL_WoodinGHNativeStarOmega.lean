import UltimateL_WoodinGHStarStamp
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h C S F : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (hr : M.mem h R) (hg : h ≠ g)

theorem gh_canonical_fresh_route_tag {w f g : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) :
    ∃ h, Fn0_d w w h ∧ h ≠ f ∧ h ≠ g := by
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨i,iw,oi⟩ := idx.fst.2.1 o ow
  obtain ⟨j,jw,oj⟩ := idx.snd.2.1 o ow
  obtain ⟨m,mw,im,jm⟩ := gh_max_nat Z (hw.isOrdinal K) iw jw
  obtain ⟨s,ms,sw⟩ := hw.1.2 m mw
  obtain ⟨h,hf,law⟩ := fn0_constant_l K (A := w) sw
  have hs := (law o s).mpr ⟨ow,rfl⟩
  refine ⟨h,hf,?_,?_⟩
  · rintro rfl
    have eq := (fn0_function_l K hf).1.2 o s i hs oi
    exact KP.mem_irrefl_d K m (im m (eq ▸ ms.predecessor_mem))
  · rintro rfl
    have eq := (fn0_function_l K hf).1.2 o s j hs oj
    exact KP.mem_irrefl_d K m (jm m (eq ▸ ms.predecessor_mem))


include real idx in
set_option maxHeartbeats 1500000 in
theorem gh_native_all_star_stages {θ T : M.Domain}
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (native : GhNativeCarrier Z w R θ f g T) (st : M.mem S T) :
    ∃ h C V L F, M.mem h R ∧ h ≠ f ∧ h ≠ g ∧
      M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T ∧
      M.IsSetFunctionFromTo J L w V ∧
      (∀ H, M.mem H V ↔ M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L) ∧
      (∀ i j H H', M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j H' L →
        ∀ a z, Rd_entry_d a z H' ↔ M.mem a R ∧ GhStarStep (M := M) w R f g h S H a z) ∧
      ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H := by
  obtain ⟨E,P,F,pres,wf,rd,ed,an⟩ := native
  obtain ⟨h,hh,hf,hg⟩ := gh_canonical_fresh_route_tag Z real.1 idx
  have hr := (real.2 h).mpr (fn0_function_l K hh)
  have root : GhFixedStarStamp Z w R θ f g S F := by
    refine ⟨T,E,P,st,pres,wf,?_,ed,fun x xr a ha => an x a xr ha⟩
    intro a b
    exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨C,rc⟩ := rd_closure_exists_l (ZF.models_kpi_l Z) T
  obtain ⟨closed,tc,_⟩ := rd_closure_spec_l (ZF.models_kpi_l Z) rc
  have star x (xc : M.mem x C) : ∃ z, M.mem z C ∧ Pair_d M z S x := by
    obtain ⟨z,zz⟩ := rd_fun_exists_l K .pair S x x
    exact ⟨z,closed .pair S x x (tc S st) xc xc z zz,zz⟩
  have ff := fn0_function_l K wf.function
  have into : M.IsSetFunctionFromTo J F R C := ⟨ff.1,ff.2.1,fun a ar => by
    obtain ⟨z,zt,az⟩ := ff.2.2 a ar; exact ⟨z,tc z zt,az⟩⟩
  obtain ⟨V,L,lf,vr,zero,step⟩ := gh_canonical_star_stages Z real idx hr hg star into
  refine ⟨h,C,V,L,F,hr,hf,hg,ff,wf.onto,lf,vr,zero,step,?_⟩
  apply real.1.induction (fun i => ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H)
  · obtainₛ B,bb := ⟪i ∈ w | ∀ H, rd_entry0_sat_l(i,H,L) → GhFixedStarStamp(w,R,θ,f,g,S,H)⟫ using J
    exact ⟨B,bb⟩
  · intro e he H eh
    exact (lf.1.2 e F H (zero e he) eh) ▸ root
  · intro i iw ih j sj H' jh
    obtain ⟨H,_,ih'⟩ := lf.2.2 i iw
    exact gh_actual_star_stamp_next Z real ad dc th idx (ih H ih') hr hg hf
      ((vr H').mp (lf.output_mem_of_pairMember jh)) (step i j H H' sj ih' jh)

#print axioms gh_native_all_star_stages
end UltimateL.Intro.RankMarker
