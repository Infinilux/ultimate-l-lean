import UltimateL_WoodinGHPresentedNorm
import UltimateL_WoodinGHOrdinalNameFibers

/-! Moschovakis coding makes every saturated subset of a presented ordinal
norm readable on its *original* names.  No ordinal-indexed union closure
or choice of a family of homogeneous witnesses is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ η F S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 2500000 in
theorem gh_saturated_norm_subset (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F))
    (sub : M.MemberSubset S η) :
    GhPointclass Z w R θ (fun x => ∃ i, Rd_entry_d x i F ∧ M.mem i S) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨G,lift⟩ := gh_rank_lift Z real co spl fn onto
  obtain ⟨U,op,cover⟩ := gh_pc_coding Z real ad dc th ord lift.1
    (gh_pc_lifted_rank Z real co spl @cmp lift) lift.2.1
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtainₛ (point) H,hf,idlaw := ⟪i ∈ η ↦ j ∈ η | GhEqual(j,i)⟫ using J
  case value => exact fun i hi => ⟨i,hi,rfl,fun _ h => h.symm⟩
  have inj : M.IsSetInjectionFromTo J H η η := ⟨hf,fun i j v h k =>
    ((idlaw _ _).mp h).2.symm.trans ((idlaw _ _).mp k).2⟩
  obtain ⟨L,_,chart⟩ := gh_program_chart Z w R η H G U a
  obtain ⟨p,pr,ps⟩ := gh_program_onto_injection Z real lift cover tags.ar tags.br tags.ab inj chart S sub
  have mark i (it : M.mem i η) : M.mem i S ↔ GhMarkedRow Z w R G U a p i := by
    refine (((chart p S).mp ps).2 i).trans ⟨?_,fun h => ⟨it,i,(idlaw _ _).mpr ⟨it,rfl⟩,h⟩⟩
    rintro ⟨_,j,ij,h⟩
    exact ((idlaw _ _).mp ij).2 ▸ h
  let body x q := ∃ y, M.mem y R ∧ Rd_entry_d q y U ∧
    (¬ GhRankLt (M:=M) η F (l y) x ∧ ¬ GhRankLt (M:=M) η F x (l y)) ∧ r y = a
  have pc : GhPointclass Z w R θ (fun x => body x p) := by
    apply gh_pc_pin_real Z real ad dc th co pr body
    apply gh_pc_ex Z real ad dc th co (body := fun t y => Rd_entry_d (r t) y U ∧
      (¬ GhRankLt (M:=M) η F (l y) (l t) ∧ ¬ GhRankLt (M:=M) η F (l t) (l y)) ∧ r y=a)
    have xx := gh_real_comp Z real co.1 co.1
    have qq := gh_real_comp Z real co.2.1 co.1
    have yy := gh_real_comp Z real co.1 co.2.1
    exact gh_pc_and Z real ad dc th (op qq co.2.1)
      (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp yy xx))
        (gh_pc_not Z real ad dc th (cmp xx yy))) (gh_pc_const Z real ad dc th
        (gh_pc_unconditional_top Z real ad dc th) (gh_real_comp Z real co.2.1 co.2.1) a))
  apply gh_pc_congr Z pc
  intro x xf
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have xr := rr xf
  obtain ⟨i,it,xi⟩ := fn.2.2 x xr
  have read y (yr : M.mem y R) := by
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    exact lift.2.2 y _ _ yr (rr (co.1.2.2 y yf)) (rr (co.2.1.2.2 y yf)) (spl y yf) i
  constructor
  · rintro ⟨y,yr,py,eq,bit⟩
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    have yi := (gh_test_equal_rank Z ord fn xr (rr (co.1.2.2 y yf)) xi).mp eq
    exact ⟨i,xi,(mark i it).mpr ⟨y,yr,py,(read y yr).mpr yi,l y,rr (co.1.2.2 y yf),bit ▸ spl y yf⟩⟩
  · rintro ⟨j,xj,js⟩
    obtain rfl := fn.1.2 _ _ _ xi xj
    obtain ⟨y,yr,py,yi,u,_,sp⟩ := (mark i it).mp js
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    exact ⟨y,yr,py,(gh_test_equal_rank Z ord fn xr (rr (co.1.2.2 y yf)) xi).mpr
      ((read y yr).mp yi),(gh_split_eq Z real.1 (spl y yf) sp).2⟩

#print axioms gh_saturated_norm_subset
end UltimateL.Intro.RankMarker
