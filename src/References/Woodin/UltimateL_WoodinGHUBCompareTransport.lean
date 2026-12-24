import UltimateL_WoodinGHUBLeftScaleSource
import UltimateL_WoodinGHUBMeetingSeed

/-! The actual comparison on an interleaved real is absolute through
a member-full embedding, even if the larger model adds reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {N : Structure.{0}} (W : N.Models ZF) (k : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "e" => k.map

set_predicate GhUBCompare / ghUBCompare_m (w Q F T n r) in M using Z,Z.1,I :=
  ⟪∃ x y, GhSplit(w,r,x,y) ∧ GhUBLeftLE(w,Q,F,T,x,y,n)⟫

include Z W in
theorem gh_ub_common_split {w r : M.Domain} (hw : M.IsOmega w) (rf : M.IsSetFunctionFromTo I r w w) :
    ∃ x y, M.IsSetFunctionFromTo I x w w ∧ M.IsSetFunctionFromTo I y w w ∧
      GhSplit Z w r x y ∧ GhSplit W (e w) (e r) (e x) (e y) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists Z hw
  have clock : GhDigits Z w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  obtain ⟨x,xf,rx⟩ := re_exists_l I Z clock.1 rf
  obtain ⟨y,yf,ry⟩ := re_exists_l I Z clock.2.1 rf
  have ew := image_omega_kp_l e k.inj k.full Z (ZF.modelsKP W) hw
  have up : GhDigits W (e w) (e l) (e h) := by
    refine ⟨image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e k.inj k.full clock.1,
      image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e k.inj k.full clock.2.1,?_,?_⟩
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e k.full clock.1.1.1 i n).mp ent
      exact image_nat_add_l Z W e k.inj k.full hw (clock.1.input_mem_of_pairMember jv) (cl.left_read _ _ jv)
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e k.full clock.2.1.1.1 i n).mp ent
      obtain ⟨t,tw,add,succ⟩ := cl.right_read _ _ jv
      exact ⟨e t,k.mem.mpr tw,image_nat_add_l Z W e k.inj k.full hw (clock.2.1.input_mem_of_pairMember jv) add,
        image_successor_l (hEN:=W.1) e k.inj k.full Z.1 succ⟩
  obtain ⟨R,real⟩ := baire_exists_l I Z hw
  obtain ⟨S,upper⟩ := baire_exists_l J W ew
  have through {a} (f : M.IsSetFunctionFromTo I a w w) : N.mem (e a) S :=
    (upper.2 _).mpr (image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e k.inj k.full f)
  have split : GhSplit Z w r x y := ⟨l,h,clock,rx,ry⟩
  have native := (gh_fixed_split Z real clock ((real.2 _).mpr rf) ((real.2 _).mpr xf) ((real.2 _).mpr yf)).mpr split
  let ρ : Env M 6 := ⟨fun j => [w,l,h,r,x,y].get j,fun _ => r⟩
  have upread : GhFixedSplit (e w) (e l) (e h) (e r) (e x) (e y) := by
    apply (ghFixedSplit_sat_l W.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    apply (delta0_image_l e k.inj k.full (ghFixedSplit_delta ..) ρ).mp
    exact (ghFixedSplit_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr native
  exact ⟨x,y,xf,yf,split,(gh_fixed_split W upper up (through rf) (through xf) (through yf)).mp upread⟩

theorem gh_ub_compare_transport {w r κ Q F T n : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (rf : Fn0_d w w r) (nw : M.mem n w)
    (ord : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F T) :
    GhUBCompare Z w Q F T n r ↔ GhUBCompare W (e w) (e Q) (e F) (e T) (e n) (e r) := by
  have ew := image_omega_kp_l e k.inj k.full Z (ZF.modelsKP W) hw
  obtain ⟨x,y,xf,yf,sp,sp'⟩ := gh_ub_common_split Z W k hw (fn0_function_l K rf)
  have transfer := gh_ub_left_comparison_absolute Z W e k.inj k.full hw ew dc ord pair words tree xf yf nw
  constructor
  · rintro ⟨u,v,s,c⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw sp s
    exact ⟨_,_,sp',transfer.mp c⟩
  rintro ⟨u,v,s,c⟩
  obtain ⟨ux,vy⟩ := gh_split_eq W ew s sp'
  subst u v
  exact ⟨_,_,sp,transfer.mpr c⟩

#print axioms gh_ub_compare_transport
end UltimateL.Intro.RankMarker
