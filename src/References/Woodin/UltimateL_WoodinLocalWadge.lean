import UltimateL_WoodinLocalUBBuild
import UltimateL_SteelCofinalBuild

/-! Local UB descends under Wadge reductions in the ambient model.
The test space stays fixed, so the reduction itself needs no rank bound. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable {w R A E : M.Domain}

theorem localUBAt_of_reduces (real : Baire_d I w R)
    (red : Reduces (M := M) w R A E) (ub : LocalUBAt Z d w R E) :
    LocalUBAt Z d w R A := by
  obtain ⟨h, map, eq⟩ := red
  intro X T f hX top cont
  obtain ⟨g, cg, read⟩ := Reduction.compose Z real top cont map
  obtain ⟨F, dense, U, hu, law⟩ := ub X T g hX top cg
  refine ⟨F, dense, U, hu, fun a ha res => (law a ha res).trans ?_⟩
  constructor
  · rintro ⟨y, hy, ay, ye⟩
    obtain ⟨x, hx, ax⟩ := cont.1.2.1 a ha
    exact ⟨x, hx, ax, (eq x hx y hy (read a x y ax ay)).mpr ye⟩
  · rintro ⟨x, hx, ax, xa⟩
    obtain ⟨y, hy, ay⟩ := cg.1.2.1 a ha
    exact ⟨y, hy, ay, (eq x hx y hy (read a x y ax ay)).mp xa⟩

theorem localUBAt_of_either_reduces (real : Baire_d I w R)
    (red : EitherReduces (M := M) w R A E) (ub : LocalUBAt Z d w R E) :
    LocalUBAt Z d w R A := by
  rcases red with pos | neg
  · exact localUBAt_of_reduces Z d real pos ub
  obtainₛ C, hc := ⟪y ∈ R | ¬ y ∈ E⟫
  have law : ∀ y, M.mem y R → (M.mem y C ↔ ¬ M.mem y E) :=
    fun y hy => (hc y).trans (and_iff_right hy)
  obtain ⟨z, _, hz⟩ := real.1.1.1
  exact localUBAt_of_reduces Z d real (reduces_of_flip_compl neg law)
    (localUBAt_compl Z d ⟨z, hz⟩ law ub)

/-- A reduction in the larger model suffices for UB inside the smaller one.
Neither the target E nor the reduction is required as a parameter of K. -/
theorem cut_ub_of_either_reduces (k : K.Models ZF) {v r : K.Domain}
    (real : Baire_d I v.val r.val) (sub : M.MemberSubset A r.val)
    (red : EitherReduces (M := M) v.val r.val A E)
    (ub : LocalUBAt Z d v.val r.val E) :
    ∃ a : K.Domain, a.val = A ∧ UniversalBaire (M := K) v r a := by
  let a : K.Domain := ⟨A, v_subset_mem_l I d.rank r.property sub⟩
  exact ⟨a, rfl, localUBAt_to_cut_ub Z d k (A := a)
    (localUBAt_of_either_reduces Z d real red ub)⟩

#print axioms localUBAt_of_reduces
#print axioms localUBAt_of_either_reduces
#print axioms cut_ub_of_either_reduces
end UltimateL.Intro.RankMarker
