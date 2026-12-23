import UltimateL_WoodinGHNativeStarOmega
import UltimateL_WoodinGHBinaryStamp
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

set_predicate GhNativeAt / ghNativeAt_m (w R θ f g T F) in M using Z, J, Z.1 :=
  ⟪∃ E P, GhPresented(w,R,θ,E) ∧ wc_map_sat_l(R,P,T,F) ∧
    (∀ a b, rd_entry0_sat_l(a,b,P) ↔ a ∈ R ∧ b ∈ R ∧ ∃ c ∈ E, GhCodePair(w,f,g,a,b,c)) ∧
    (∀ a b z y, rd_entry0_sat_l(a,z,F) → rd_entry0_sat_l(b,y,F) → (rd_entry0_sat_l(a,b,P) ↔ z ∈ y)) ∧
    (∀ x ∈ R, ∀ a, GhCodePair(w,f,g,x,f,a) → rd_entry0_sat_l(a,x,F))⟫


theorem gh_nativeAt_parts {w R θ f g T F : M.Domain} (chart : GhNativeAt Z w R θ f g T F) :
    ∃ E P, GhPresented Z w R θ E ∧ Wc_map_d R P T F ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
      (∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem z y)) ∧
      (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F) := by
  obtain ⟨E,P,p,wf,rd,ed,mark⟩ := chart
  refine ⟨E,P,p,wf,?_,ed,fun x a xr xa => mark x xr a xa⟩
  intro a b
  exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)

include real idx in
set_option maxHeartbeats 1500000 in
theorem gh_fixed_all_binary_pair_stages {θ T : M.Domain}
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (native : GhNativeAt Z w R θ f g T F) (st : M.mem S T) :
    ∃ h C V L, M.mem h R ∧ h ≠ f ∧ h ≠ g ∧
      M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T ∧
      M.IsSetFunctionFromTo J L w V ∧
      (∀ H, M.mem H V ↔ M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L) ∧
      (∀ i j H H', M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j H' L →
        ∀ a z, Rd_entry_d a z H' ↔ M.mem a R ∧ GhBinaryPairStep (M := M) w R f g h H a z) ∧
      ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H := by
  obtain ⟨E,P,pres,wf,rd,ed,an⟩ := gh_nativeAt_parts Z native
  obtain ⟨h,hh,hf,hg⟩ := gh_canonical_fresh_route_tag Z real.1 idx
  have hr := (real.2 h).mpr (fn0_function_l K hh)
  have root : GhFixedStarStamp Z w R θ f g S F := by
    refine ⟨T,E,P,st,pres,wf,?_,ed,fun x xr a ha => an x a xr ha⟩
    intro a b
    exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨C,rc⟩ := rd_closure_exists_l (ZF.models_kpi_l Z) T
  obtain ⟨closed,tc,_⟩ := rd_closure_spec_l (ZF.models_kpi_l Z) rc
  have star x y (xc : M.mem x C) (yc : M.mem y C) : ∃ z, M.mem z C ∧ Pair_d M z x y := by
    obtain ⟨z,zz⟩ := rd_fun_exists_l K .pair x y x
    exact ⟨z,closed .pair x y x xc yc xc z zz,zz⟩
  have ff := fn0_function_l K wf.function
  have into : M.IsSetFunctionFromTo J F R C := ⟨ff.1,ff.2.1,fun a ar => by
    obtain ⟨z,zt,az⟩ := ff.2.2 a ar; exact ⟨z,tc z zt,az⟩⟩
  obtain ⟨V,L,lf,vr,zero,step⟩ := gh_canonical_binary_pair_stages Z real idx hr hg star into
  refine ⟨h,C,V,L,hr,hf,hg,ff,wf.onto,lf,vr,zero,step,?_⟩
  apply real.1.induction (fun i => ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H)
  · obtainₛ B,bb := ⟪i ∈ w | ∀ H, rd_entry0_sat_l(i,H,L) → GhFixedStarStamp(w,R,θ,f,g,S,H)⟫ using J
    exact ⟨B,bb⟩
  · intro e he H eh
    exact (lf.1.2 e F H (zero e he) eh) ▸ root
  · intro i iw ih j sj H' jh
    obtain ⟨H,_,ih'⟩ := lf.2.2 i iw
    exact gh_actual_binary_pair_stamp_next Z real ad dc th idx (ih H ih') hr hg hf
      ((vr H').mp (lf.output_mem_of_pairMember jh)) (step i j H H' sj ih' jh)

#print axioms gh_fixed_all_binary_pair_stages
end UltimateL.Intro.RankMarker
