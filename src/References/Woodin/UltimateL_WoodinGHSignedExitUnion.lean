import UltimateL_WoodinGHJumpRoot
import UltimateL_WoodinGHReadySignedTable

/-! Signed upper bounds by any one exit-length union suffice. Pullback
records which sign actually decomposes. There is no assertion that
both signs admit a positive decomposition, nor any closure under
complement of all κ-unions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ F I A S T U X : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I)

def GhExitUnion (w R θ κ U : M.Domain) : Prop :=
  ∃ W, (∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A) ∧
      GhIndexUnion (M:=M) R W κ U

include real ad dc th finite in
set_option maxHeartbeats 1600000 in
theorem gh_exit_union_pull (union : GhExitUnion Z w R θ κ U)
    (xr : M.MemberSubset X R) (red : Reduces (M:=M) w R X U) :
    GhExitUnion Z w R θ κ X := by
  obtain ⟨W,parts,un⟩ := union
  obtain ⟨f,map,law⟩ := red
  have fn := fn0_function_l K map.1
  obtainₛ L,l := ⟪κ ∪ R⟫
  obtainₛ V,_rel,get := ⟪i,x ∈ L | ∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(i,y,W)⟫ using J
  have read i x y (ik : M.mem i κ) (pr : M.mem x R) (yr : M.mem y R) (xy : Rd_entry_d x y f) :
      Rd_entry_d i x V ↔ Rd_entry_d i y W := by
    constructor
    · intro ix
      obtain ⟨_,_,z,_,xz,iz⟩ := (get i x).mp ix
      obtain rfl := fn.1.2 x y z xy xz
      exact iz
    · intro iy
      exact (get i x).mpr ⟨(l i).mpr (.inl ik),(l x).mpr (.inr pr),y,yr,xy,iy⟩
  refine ⟨V,?_,?_⟩
  · intro i ik B cell
    obtain ⟨C,c⟩ := gh_index_cell Z R W i
    have br : M.MemberSubset B R := fun x h => ((cell x).mp h).1
    apply gh_presented_down Z real ad dc th finite (parts i ik C c)
    apply (gh_signed_iff_either_reduces Z real finite br).mpr
    exact .inl ⟨f,map,fun x pr y yr xy => ((cell x).trans (and_iff_right pr)).trans
      ((read i x y ik pr yr xy).trans ((c y).trans (and_iff_right yr)).symm)⟩
  · intro x
    by_cases pr : M.mem x R
    · obtain ⟨y,yr,xy⟩ := fn.2.2 x pr
      rw [law x pr y yr xy,un y,and_iff_right yr,and_iff_right pr]
      exact exists_congr fun i => and_congr_right fun ik => (read i x y ik pr yr xy).symm
    · exact iff_of_false (fun h => pr (xr x h)) (fun h => pr h.1)

include real ad dc th finite in
theorem gh_exit_union_signed_pull (union : GhExitUnion Z w R θ κ U)
    (xr : M.MemberSubset X R) (red : GhSignedReducible Z R I X U) :
    GhExitUnion Z w R θ κ X ∨
      ∃ D, (∀ x, M.mem x D ↔ M.mem x R ∧ ¬ M.mem x X) ∧ GhExitUnion Z w R θ κ D := by
  rcases (gh_signed_iff_either_reduces Z real finite xr).mp red with pos|⟨f,map,law⟩
  · exact .inl (gh_exit_union_pull Z real ad dc th finite union xr pos)
  obtainₛ D,d := ⟪x ∈ R | x ∉ X⟫
  refine .inr ⟨D,d,gh_exit_union_pull Z real ad dc th finite union
    (fun x h => ((d x).mp h).1) ⟨f,map,?_⟩⟩
  intro x pr y yr xy
  exact ((d x).trans (and_iff_right pr)).trans
    ((not_congr (law x pr y yr xy)).trans Classical.not_not)

include real finite in
set_option maxHeartbeats 1100000 in
theorem gh_ready_under_signed_map (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (ut : M.mem U T) (xr : M.MemberSubset X R) (red : GhSignedReducible Z R I X U) :
    M.mem X T := by
  obtain ⟨P,_,_,pt,_,_,tab⟩ := gh_ready_signed_table Z real seed tr st ready ut
  obtain ⟨c,cr,rows⟩ := (tab.1 X).mpr ((gh_signed_iff_either_reduces Z real finite xr).mp red)
  obtain ⟨rt,_⟩ := gh_basis_in_actual_ready Z real seed tr st ready
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [c,P].get i,fun _ => c⟩
  obtain ⟨D,dt,d⟩ := plain_jensen_limit_separation Z lim seed.transitive lev rt φ ρ
    (Fin.cases (tr R rt c cr) (Fin.cases pt (fun j => j.elim0)))
  suffices D=X by exact this ▸ dt
  apply Z.1.eq_of_same_members
  intro x
  have see : φ.toUnarySchema.denote ρ x ↔ Rd_entry_d c x P := by
    simp only [schema_read,φ,rd_entry0_sat_l Z.1]
    rfl
  exact (d x).trans ⟨fun h => (rows x h.1).mp (see.mp h.2),
    fun h => ⟨xr x h,see.mpr ((rows x (xr x h)).mpr h)⟩⟩

#print axioms gh_exit_union_pull
#print axioms gh_exit_union_signed_pull
#print axioms gh_ready_under_signed_map
end UltimateL.Intro.RankMarker
