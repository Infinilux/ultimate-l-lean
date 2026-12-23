import UltimateL_WoodinGHFixedJensenStep
/-! One sequence *inside* M, chosen by its existing full DC on a bounded
set of candidate charts. No sequence of homogeneous trees is selected,
and there is no claim that the individual inclusion steps are minimal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T S F C : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)


set_predicate GhIndexedJensenChart / ghIndexedJensenChart_m (w R θ f g S i F) in M using Z,J,Z.1 :=
  ⟪∃ T, Relative.ja_value_sat_l(S,i,T) ∧ GhNativeAt(w,R,θ,f,g,T,F)⟫

set_predicate GhIndexedJensenNext / ghIndexedJensenNext_m (w R θ f g S F H) in M using Z,J,Z.1 :=
  ⟪GhStageLift(w,R,θ,f,g,F,H) ∧ ∀ i ∈ w, GhIndexedJensenChart(w,R,θ,f,g,S,i,F) →
     ∀ j ∈ w, KP.succ0_sat_l(j,i) → GhIndexedJensenChart(w,R,θ,f,g,S,j,H)⟫

theorem gh_nativeAt_unique_range {T U F : M.Domain} (t : GhNativeAt Z w R θ f g T F)
    (u : GhNativeAt Z w R θ f g U F) : T=U := by
  obtain ⟨_,_,_,wt,_⟩ := t
  obtain ⟨_,_,_,wu,_⟩ := u
  apply Z.1.eq_of_same_members
  intro z
  exact ⟨fun zt => by
    obtain ⟨a,_,az⟩ := wt.onto z zt
    exact (wu.function.bound_l az).2, fun zu => by
    obtain ⟨a,_,az⟩ := wu.onto z zu
    exact (wt.function.bound_l az).2⟩

include real ad dc th idx in
set_option maxHeartbeats 2100000 in
theorem gh_genuine_jensen_dc_levels {o : M.Domain} (ee : ∀ a, ¬ M.mem a o)
    (start : GhNativeAt Z w R θ f g S F) (top : Relative.Ja_value_d S w C) :
    ∃ V L, M.IsSetFunctionFromTo J L w V ∧
      (∀ H, M.mem H V → M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L) ∧
      (∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhIndexedJensenChart Z w R θ f g S i H) ∧
      ∀ i j H G, M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j G L →
        GhStageLift Z w R θ f g H G := by
  let zk := ZF.models_kpi_l Z
  have wo := real.1.isOrdinal K
  obtain ⟨oe,ep,ew⟩ := real.1.1.1
  have oeEq : oe=o := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (ep x) (ee x))
  subst oe
  obtain ⟨D,zeroD⟩ := Relative.ja_value_exists_l S zk o
  have zEq : D=S := Relative.ja_zero_l S zk ee zeroD
  have zeroS : Relative.Ja_value_d S o S := Eq.mp (congrArg (Relative.Ja_value_d S o) zEq) zeroD
  obtain ⟨V₀,space⟩ := ZF.exists_functionSpace Z J R C
  obtainₛ V,vr := ⟪H ∈ V₀ | ∃ i ∈ w, GhIndexedJensenChart(w,R,θ,f,g,S,i,H)⟫
  obtainₛ Drel,drel,dr := ⟪H,G ∈ V | GhIndexedJensenNext(w,R,θ,f,g,S,H,G)⟫ using J
  have fv {i T G} (iw : M.mem i w) (lev : Relative.Ja_value_d S i T) (chart : GhNativeAt Z w R θ f g T G) : M.mem G V := by
    obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z chart
    have ff := fn0_function_l K wc.function
    have tc := Relative.ja_mono_l S zk (wo.transitive i iw) lev top
    exact (vr G).mpr ⟨(space G).mpr ⟨ff.1,ff.2.1,fun a ar => by
      obtain ⟨z,zt,az⟩ := ff.2.2 a ar; exact ⟨z,tc z zt,az⟩⟩,i,iw,T,lev,chart⟩
  have serial H (hv : M.mem H V) : ∃ G, M.mem G V ∧ Rd_entry_d H G Drel := by
    obtain ⟨_,i,iw,T,lev,chart⟩ := (vr H).mp hv
    obtain ⟨U,G,step,next,lift⟩ := gh_fixed_jensen_succ_lift Z real ad dc th idx chart
    have forward {j k} (jw : M.mem j w) (ch : GhIndexedJensenChart Z w R θ f g S j H) (kj : M.SuccessorOf k j) :
        Relative.Ja_value_d S k U := by
      obtain ⟨T',lev',chart'⟩ := ch
      obtain rfl := gh_nativeAt_unique_range Z chart chart'
      obtain ⟨U',levU⟩ := Relative.ja_value_exists_l S zk k
      have eqU : U'=U := jh_step_unique_l zk (Relative.ja_successor_l S zk (wo.mem jw) kj lev' levU) step
      exact Eq.mp (congrArg (Relative.Ja_value_d S k) eqU) levU
    obtain ⟨j,js,jw⟩ := real.1.1.2 i iw
    have gx := fv jw (forward iw ⟨T,lev,chart⟩ js) next
    exact ⟨G,gx,(dr H G).mpr ⟨hv,gx,lift,fun j jw jc k _ kj => ⟨U,forward jw jc kj,next⟩⟩⟩
  obtain ⟨L,lf,zero,step⟩ := dc V Drel F (fv ew zeroS start) serial
  have nxt i j H G (sj : M.SuccessorOf j i) (ih : Rd_entry_d i H L) (jg : Rd_entry_d j G L) :=
    ((dr H G).mp (step i j H G sj ih jg)).2.2
  refine ⟨V,L,lf,fun H hv => (space H).mp ((vr H).mp hv).1,zero,?_,fun i j H G sj ih jg => (nxt i j H G sj ih jg).1⟩
  apply real.1.induction (fun i => ∀ H, Rd_entry_d i H L → GhIndexedJensenChart Z w R θ f g S i H)
  · obtainₛ B,bb := ⟪i ∈ w | ∀ H, rd_entry0_sat_l(i,H,L) → GhIndexedJensenChart(w,R,θ,f,g,S,i,H)⟫ using J
    exact ⟨B,bb⟩
  · intro i ei H ih
    have iEq : i=o := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (ei x) (ee x))
    subst i
    exact lf.1.2 o F H (zero o ee) ih ▸ ⟨S,zeroS,start⟩
  · intro i iw ih j sj G jg
    obtain ⟨H,_,ih'⟩ := lf.2.2 i iw
    exact (nxt i j H G sj ih' jg).2 i iw (ih H ih') j (lf.input_mem_of_pairMember jg) sj

#print axioms gh_genuine_jensen_dc_levels
end UltimateL.Intro.RankMarker
