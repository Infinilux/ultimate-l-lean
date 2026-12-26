import UltimateL_WoodinGHFixedRudAdvance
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

set_predicate GhRudChartAdvance / ghRudChartAdvance_m (w R θ f g F H) in M using Z, J, Z.1, K :=
  ⟪GhStageLift(w,R,θ,f,g,F,H) ∧ ∃ T, GhNativeAt(w,R,θ,f,g,T,F) ∧
     ∀ z, rd_value_sat_l(T,z) → ∃ q ∈ R, rd_entry0_sat_l(q,z,H)⟫

include real ad dc th idx in
set_option maxHeartbeats 1700000 in
theorem gh_rud_dc_stages (native : GhNativeAt Z w R θ f g T F) (st : M.mem S T)
    (rc : Rd_closure_d T C) :
    ∃ V L, M.IsSetFunctionFromTo J L w V ∧
      (∀ H, M.mem H V → M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L) ∧
      (∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H) ∧
      ∀ i j H G, M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j G L →
        GhRudChartAdvance Z w R θ f g H G := by
  have spec := rd_closure_spec_l (ZF.models_kpi_l Z) rc
  obtain ⟨V₀,space⟩ := ZF.exists_functionSpace Z J R C
  obtainₛ V,vr := ⟪H ∈ V₀ | GhFixedStarStamp(w,R,θ,f,g,S,H)⟫
  obtainₛ D,drel,dr := ⟪H,G ∈ V | GhRudChartAdvance(w,R,θ,f,g,H,G)⟫ using J
  have widen {X H : M.Domain} (fn : M.IsSetFunctionFromTo J H R X) (xc : M.MemberSubset X C) :
      M.IsSetFunctionFromTo J H R C := ⟨fn.1,fn.2.1,fun a ar => by
    obtain ⟨z,zx,az⟩ := fn.2.2 a ar
    exact ⟨z,xc z zx,az⟩⟩
  have stampOf {X H} (x : GhNativeAt Z w R θ f g X H) (sx : M.mem S X) :
      GhFixedStarStamp Z w R θ f g S H := by
    obtain ⟨E,P,p,wf,rd,ed,anch⟩ := x
    exact ⟨X,E,P,sx,p,wf,rd,ed,anch⟩
  have keep₀ := native
  obtain ⟨E,P,_,wf,_⟩ := keep₀
  have fv := (vr F).mpr ⟨(space F).mpr (widen (fn0_function_l K wf.function) spec.2.1), stampOf native st⟩
  have serial H (hv : M.mem H V) : ∃ G, M.mem G V ∧ Rd_entry_d H G D := by
    obtain ⟨hspace,stamp⟩ := (vr H).mp hv
    obtain ⟨X,E,P,sx,p,wc,rd,ed,anch⟩ := stamp
    have cx : M.MemberSubset X C := by
      intro x xx; obtain ⟨a,_,ax⟩ := wc.onto x xx
      exact ((space H).mp hspace).output_mem_of_pairMember ax
    have native' : GhNativeAt Z w R θ f g X H := ⟨E,P,p,wc,rd,ed,anch⟩
    obtain ⟨U,G,un,lift,uc,xu,step⟩ := gh_rud_advance_in_hull Z real ad dc th idx native' sx spec.1 cx
    have keep₁ := un
    obtain ⟨E',P',_,wc',_⟩ := keep₁
    have gv := (vr G).mpr ⟨(space G).mpr (widen (fn0_function_l K wc'.function) uc),stampOf un (xu S sx)⟩
    exact ⟨G,gv,(dr H G).mpr ⟨hv,gv,lift,X,native',fun z zv => wc'.onto z (step z zv)⟩⟩
  obtain ⟨L,lf,zero,step⟩ := dc V D F fv serial
  exact ⟨V,L,lf,fun H hv => (space H).mp ((vr H).mp hv).1, zero,
    fun _ _ H ih => ((vr H).mp (lf.output_mem_of_pairMember ih)).2,
    fun i j H G sj ih jg => ((dr H G).mp (step i j H G sj ih jg)).2.2⟩

#print axioms gh_rud_dc_stages
end UltimateL.Intro.RankMarker
