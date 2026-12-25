import UltimateL_WoodinKWPathSet

/-! The actual degree sequence is cofinal for the ground Y-HOD degrees.
Membership in the old parameter-HOD must not be replaced by membership
in the exterior parameter-HOD; they are different structures. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000
variable {G : M.Domain → Prop} (gen : Generic_d M P O P G)
variable {R Y : M.Domain} (real : Baire_d J w R)
    (dom : GhKWDegrees Y R D) (cones : GhKWMartin Y R D U)
include f gen real dom cones

theorem gh_kw_path_reals {a : M.Domain} (ar : M.mem a R) :
    ∃ n, M.mem n w ∧ ∀ i d, GhKWPathRow (M:=M) G i d → ¬ M.mem i n →
      (∃ x, M.mem x d) ∧ ∀ x, M.mem x d → ∀ q, KPair_d M q Y x → Hb_d q a := by
  obtainₛ B,read := ⟪d ∈ D | ∀ x ∈ d, GhKWBelow(Y,x,a)⟫
  have bu : M.mem B U := by
    refine (cones B).mpr ⟨fun d db => ((read d).mp db).1,a,ar,?_⟩
    intro x xr xa d cls
    exact (read d).mpr ⟨(dom d).mpr ⟨x,xr,cls⟩,fun y yd =>
      gh_kw_below_trans Z ((cls y).mp yd).2.2 xa⟩
  obtain ⟨n,nw,late⟩ := gh_kw_path_tail Z f gen bu
  refine ⟨n,nw,fun i d row ni => ?_⟩
  obtain ⟨dd,good⟩ := (read d).mp (late i d row ni)
  obtain ⟨x,xr,cls⟩ := (dom _).mp dd
  have refl := gh_kw_below_refl Z Y x
  exact ⟨⟨x,(cls x).mpr ⟨xr,refl,refl⟩⟩,fun y yd q p =>
    (gh_kw_real_hod Z real.1 (fn0_of_function_l K ((real.2 a).mp ar))).mpr
      ((gh_kw_below_at Z p).mp (good y yd))⟩

theorem gh_kw_path_real_coverage (a : M.Domain) :
    M.mem a R ↔ ∃ i d x q, GhKWPathRow (M:=M) G i d ∧ M.mem x d ∧ KPair_d M q Y x ∧
      Fn0_d w w a ∧ Hb_d q a := by
  constructor
  · intro ar
    obtain ⟨n,nw,late⟩ := gh_kw_path_reals Z f gen real dom cones ar
    obtain ⟨p,pg,s,F,d,pair,nd⟩ := gh_kw_generic_coordinate Z f gen nw
    have row : GhKWPathRow (M:=M) G n d := ⟨p,pg,s,F,pair,nd⟩
    obtain ⟨⟨x,xd⟩,each⟩ := late n d row (KP.mem_irrefl_d K n)
    obtain ⟨q,py⟩ := J.total Y x
    exact ⟨n,d,x,q,row,xd,py,fn0_of_function_l K ((real.2 _).mp ar),each x xd q py⟩
  · rintro ⟨_,_,_,_,_,_,_,aa,_⟩
    exact (real.2 a).mpr (fn0_function_l K aa)

#print axioms gh_kw_path_reals
#print axioms gh_kw_path_real_coverage
end UltimateL.Intro.RankMarker
