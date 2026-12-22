import UltimateL_WoodinGHDenseBranch
import UltimateL_WoodinGHTraceGraph

/-! A measure-free sufficient condition for the marked code.
The two sets of finite words may depend on the test map. They need
only give correct signs on its image, and one generic branch through
each condition. The negative sign is first to match the old supply. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhMapCover (d : RankCut W) (w r : H.Domain) (E : M.Domain) : Prop :=
  ∀ X τ l P U, H.mem X d.X → H.mem P d.X → H.mem U d.X →
    (∃ a, H.mem a X) → ∀ o : OpenPoset (M := H) X τ P U,
    Continuous (M := H) w r X τ l →
    ∃ L Y F T S, H.IsCartesianProduct I Y w L ∧ Fseq_space_d I w Y F ∧
      (∀ a b, H.mem a X → H.mem b r → Rd_entry_d a b l →
        (Tp_projection_d I w w Y F T b → ¬ M.mem b.val E) ∧
        (Tp_projection_d I w w Y F S b → M.mem b.val E)) ∧
      GhDenseBranch W o w r l Y F T S

/-- Actual descent from the old cofinal systems to the map test. -/
theorem gh_map_cover_of_systems (d : RankCut W) (k : (d.model W).Models ZFC)
    {w r : H.Domain} (hw : H.mem w d.X) (real : Baire_d I w r)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) {E : M.Domain}
    (systems : GhNegativeSystems Z d w (fun b => M.mem b E)) :
    GhMapCover Z d w r E := by
  obtain ⟨_,B,_,sign,trees,_⟩ :=
    hod_hc_code_of_negative_systems Z d k hw real count (fun b => M.mem b E) systems
  intro X τ l P U _ hp hu ne o cont
  obtain ⟨L,Y,F,T,S,_,prod,words,_,_,pair,cover⟩ :=
    localTreeUB_of_localTreeBaire W d trees P U hp hu (o.cond W)
  obtain ⟨μ,_,unif⟩ := branch_name W o (hod_zfc Z) ne cont real cover
  refine ⟨L,Y,F,T,S,prod,words,?_,gh_dense_of_uniform W o count unif⟩
  intro a b _ br _
  have both := pair b (fn0_of_function_l (ZF.modelsKP W) ((real.2 b).mp br))
  exact ⟨fun h => ((sign b).mp (both.1.mp h)).2,fun h =>
    Classical.byContradiction fun no => (both.2.mp h) ((sign b).mpr ⟨br,no⟩)⟩

/-- The code itself is recovered by ordinary OD separation. Both its
existence and the sign on all HOD reals are independent of the cover. -/
theorem gh_low_trace {w r f g x : H.Domain} {R E P : M.Domain}
    (upper : Baire_d J w.val R) (lower : Baire_d I w r)
    (sol : GhLowSolution Z R w f g x E P) :
    ∃ T, ∀ b, H.mem b T ↔ H.mem b r ∧ M.mem b.val E := by
  have od := gh_od_of_sigma21 Z upper (hod_od_l x.property) (hod_od_l f.property)
    (hod_od_l g.property) sol.1.1 sol.2.1
  obtain ⟨T,read⟩ := hod_measure_trace Z od
  refine ⟨T,fun b => ?_⟩
  have hit : H.mem b T ↔ M.mem b.val E := (read b.val).trans (and_iff_left b.property)
  let i := ghHodIncl Z
  refine hit.trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact (lower.2 b).mpr (fn0_function_l (ZF.modelsKP W)
    ((rq_fn_image_l W Z i.map i.inj i.full w w b).mpr
      (fn0_of_function_l (ZF.modelsKP Z) ((upper.2 b.val).mp (sol.1.1 _ h)))))

theorem gh_local_code_of_map_cover (d : RankCut W) (k : (d.model W).Models ZFC)
    {w r T : H.Domain} {E : M.Domain} (real : Baire_d I w r)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    (trace : ∀ b, H.mem b T ↔ H.mem b r ∧ M.mem b.val E)
    (cover : GhMapCover Z d w r E) :
    LocalUBAt W d w r T := by
  have ZH := ZFC.models_zf_l (hod_zfc Z)
  obtainₛ B, read := ⟪b ∈ r | ¬ b ∈ T⟫ using I
  obtain ⟨z,_,zw⟩ := real.1.1.1
  apply localUBAt_compl W d (B := B) ⟨z,zw⟩
  · intro b br
    rw [read, and_iff_right br]
    exact ⟨fun h no => no h,Classical.byContradiction⟩
  intro X τ l hx top cont
  by_cases ne : ∃ a, H.mem a X
  · obtain ⟨P,U,hp,hu,o⟩ := open_poset_in_cut W d (ZFC.models_zf_l k) hx top
    obtain ⟨L,Y,F,N,A,prod,words,sign,dense⟩ := cover X τ l P U hx hp hu ne o cont
    apply gh_residual_of_dense W o (hod_zfc Z) count ne real cont prod words dense
    intro a b ha br ab
    have s := sign a b ha br ab
    exact ⟨fun h => (read b).mpr ⟨br,fun t => s.1 h ((trace b).mp t).2⟩,
      fun h bb => ((read b).mp bb).2 ((trace b).mpr ⟨br,s.2 h⟩)⟩
  · exact empty_baire W w r B l top ne

def GhCodeMapCovers : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P →
    GhMarked Z w.val R f.val g.val P →
    let L := ZFC.models_zf_l (hod_zfc Z)
    ∀ d : RankCut L, ∀ k : (d.model L).Models ZFC, Ultimate (ZFC.models_zf_l k) →
      (hod_model_l Z).mem w d.X → (hod_model_l Z).mem r d.X →
      GhMapCover Z d w r E

theorem gh_code_map_covers_of_systems (systems : GhCodeSystems) : GhCodeMapCovers := by
  intro V C count pc ω R A S hr sub ub t D w r f g x problem E P sol mark _ d k uk hw hd
  let B := la_model_zf_l S D t.transitive
  have small := gh_count_submodel (V := V) (N := hod_model_l B) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  exact gh_map_cover_of_systems B d k hw problem.2.1 small
    (systems V C count pc hr sub ub t w r f g x problem E P sol mark d k uk hw hd)

#print axioms gh_low_trace
#print axioms gh_local_code_of_map_cover
#print axioms gh_code_map_covers_of_systems
end UltimateL.Intro.RankMarker
