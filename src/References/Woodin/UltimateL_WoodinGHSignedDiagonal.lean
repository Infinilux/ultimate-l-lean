import UltimateL_WoodinGHReadyUnionExit
import UltimateL_WoodinGHPointEvaluation
import UltimateL_WoodinGHCutFiber
import UltimateL_WoodinGHAnchorPresentation

/-! Signed diagonal jump. The existential quantifier over runs is
resolved by the proved pointclass projection theorem, not by a choice
of total or valid codes. To rule out a reduction we use a code only
for the actual map alleged to reduce the diagonal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSignedSelf / ghSignedSelf_m (w R F P d j X p) in M using Z, Z.1 :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhSplit(w,p,a,b) ∧ rd_entry0_sat_l(a,j,F) ∧
    ∃ c ∈ R, ∃ s ∈ R, GhSplit(w,b,c,s) ∧ ¬ ∃ y ∈ R, GhRun(P,c,p,y) ∧ (y ∈ X ↔ GhEqual(s,d))⟫

variable {w R θ κ η F P d j X : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
theorem gh_norm_point_fibres (norm : GhLocalNorm Z w R θ κ) :
    ∃ η F, M.IsOrdinal η ∧ M.MemberSubset κ η ∧ M.IsSetFunctionFromTo J F R η ∧
      M.IsSetSurjectiveOnto J F R η ∧
      ∀ i, M.mem i κ → GhPointclass Z w R θ (fun t => Rd_entry_d t i F) := by
  obtain ⟨η,N,ord,sub,fn,onto,cuts⟩ := norm
  refine ⟨η,N,ord,sub,fn,onto,?_⟩
  intro i ik
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨Y,pres,test⟩ := cuts i ik
  have lt : GhBinaryTest Z w R θ (GhCutLess (M:=M) η N i) := by
    apply gh_pc_binary Z real ad dc th co
    refine ⟨Y,pres,fun p pf => ?_⟩
    exact test p ((real.2 p).mpr (fn0_function_l K pf))
      _ ((real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf)))
      _ ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))) (spl p pf)
  exact gh_pc_cut_fiber Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th)
    ord fn onto @lt (sub i ik) (gh_real_id Z real)

include real ad dc th in
set_option maxHeartbeats 1900000 in
theorem gh_pc_signed_self (test : GhResponseTest Z w R θ P)
    (fib : GhPointclass Z w R θ (fun t => Rd_entry_d t j F))
    (pres : GhPresented Z w R θ X) (d : M.Domain) :
    GhPointclass Z w R θ (GhSignedSelf Z w R F P d j X) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have pcX : GhPointclass Z w R θ (fun x => M.mem x X) := ⟨X,pres,fun _ _ => Iff.rfl⟩
  have code := gh_real_comp Z real co.1 co.2.1
  have tag := gh_real_comp Z real co.2.1 co.2.1
  have sign := gh_pc_const Z real ad dc th (gh_pc_unconditional_top Z real ad dc th)
    (gh_real_comp Z real tag co.1) d
  have both := gh_pc_iff Z real ad dc th (gh_pc_subst Z real ad dc th co.2.1 pcX) sign
  have run := test (gh_real_comp Z real code co.1) co.1 co.2.1
  have pred := gh_pc_ex Z real ad dc th
    (body:=fun x y => GhRun (M:=M) P (l (r x)) x y ∧ (M.mem y X ↔ r (r x) = d)) co
    (gh_pc_and Z real ad dc th run both)
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_subst Z real ad dc th co.1 fib) (gh_pc_not Z real ad dc th pred))
  intro p pf
  have rf := co.2.1.2.2 p pf
  constructor
  · rintro ⟨aj,no⟩
    exact ⟨l p,(real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf)),
      r p,(real.2 _).mpr (fn0_function_l K rf),spl p pf,aj,
      l (r p),(real.2 _).mpr (fn0_function_l K (co.1.2.2 _ rf)),
      r (r p),(real.2 _).mpr (fn0_function_l K (co.2.1.2.2 _ rf)),spl _ rf,no⟩
  · rintro ⟨a,_,b,_,ab,aj,c,_,s,_,cs,no⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl p pf) ab
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ rf) cs
    exact ⟨aj,no⟩

#print axioms gh_norm_point_fibres
#print axioms gh_pc_signed_self
end UltimateL.Intro.RankMarker
