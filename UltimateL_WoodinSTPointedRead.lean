import UltimateL_WoodinGHSConstructiblePlay
import UltimateL_WoodinGHPointEvaluation
import UltimateL_WoodinGHPointPairs
import UltimateL_WoodinGHOrdinalNameFibers

/-! The range of the first player's strategy is uniformly in the
presented pointclass as a relation of the real strategy code and
the output real. Both finite play consistency and the fixed
subsequence test are closed. No correctness of strategy codes
and no definability of the refined set are assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ T E V L : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_st_follows_test (num : Gs_number_d J w T E) (V : M.Domain) :
    GhBinaryTest Z w R θ (Gs_follows_d true w T E V) := by
  intro a b na nb
  obtain ⟨G,_,p⟩ := na.1
  obtain ⟨H,_,q⟩ := nb.1
  obtainₛ Y,law := ⟪x ∈ R | ∃ c r, rd_entry0_sat_l(x,c,G) ∧ rd_entry0_sat_l(x,r,H) ∧
    Gs_follows_d[true] (w,T,E,V,c,r)⟫ using J
  refine gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A:=Y) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),a x,b x,
      (p x xf _).mpr rfl,(q x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,c,r,xc,xr,h⟩
    obtain rfl := (p x xf c).mp xc
    obtain rfl := (q x xf r).mp xr
    exact h
  intro x xf lim n nw turn s st sf sx d dw nd
  obtain ⟨i,iw,si⟩ := num.function.1.2.2 s st
  obtain ⟨p,pw,code⟩ := gh_named_digit Z real na xf iw
  obtain ⟨m,nm,mw⟩ := real.1.1.2 n nw
  obtain ⟨q,qw,run⟩ := gh_name_continuous Z real nb xf m mw
  obtain ⟨u,uw,pu,qu⟩ := gh_max_nat Z (real.1.isOrdinal K) pw qw
  obtain ⟨y,yf,near,h⟩ := lim u uw
  have close := run y yf (gh_near_down qu near)
  have sub : M.MemberSubset n m := fun v vn => (nm v).mpr (.inl vn)
  obtain ⟨j,_,sj,jd⟩ := h n nw turn s st sf
    (gh_near_sub Z sf sx (gh_near_down sub close)) d dw ((close n nm.predecessor_mem d).mp nd)
  obtain rfl := num.function.1.1.2 s i j si sj
  exact ⟨_,iw,si,(code y yf (gh_near_down pu near) d).mpr jd⟩

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_st_subsequence_test (lf : M.IsSetFunctionFromTo J L w w) :
    GhBinaryTest Z w R θ (Re_d J L) := by
  intro a b na nb
  obtain ⟨G,_,p⟩ := na.1
  obtain ⟨H,_,q⟩ := nb.1
  obtainₛ Y,law := ⟪x ∈ R | ∃ r u, rd_entry0_sat_l(x,r,G) ∧ rd_entry0_sat_l(x,u,H) ∧
    Re_d(L,r,u)⟫ using J
  refine gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A:=Y) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),a x,b x,
      (p x xf _).mpr rfl,(q x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,r,u,xr,xu,h⟩
    obtain rfl := (p x xf r).mp xr
    obtain rfl := (q x xf u).mp xu
    exact h
  intro x xf lim
  have bx := fn0_function_l K (nb.2.2 _ xf)
  refine ⟨bx.1.1,?_⟩
  intro i v
  by_cases iw : M.mem i w
  · obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
    obtain ⟨p,pw,out⟩ := gh_named_digit Z real nb xf iw
    obtain ⟨q,qw,inp⟩ := gh_named_digit Z real na xf jw
    obtain ⟨u,uw,pu,qu⟩ := gh_max_nat Z (real.1.isOrdinal K) pw qw
    obtain ⟨y,yf,near,h⟩ := lim u uw
    refine (out y yf (gh_near_down pu near) v).trans ((h.2 i v).trans ?_)
    apply exists_congr
    intro k
    apply and_congr_right
    intro ik
    obtain rfl := lf.1.2 i j k ij ik
    exact (inp y yf (gh_near_down qu near) v).symm
  exact iff_of_false (fun iv => iw (bx.input_mem_of_pairMember iv))
    (fun ⟨_,ij,_⟩ => iw (lf.input_mem_of_pairMember ij))

set_predicate GhSTPointed / ghSTPointed_m (w R T E V L c x) in M using Z.1, J :=
  ⟪∃ r ∈ R, Gs_follows_d[true] (w,T,E,V,c,r) ∧ Re_d(L,r,x)⟫

include real ad dc th in
theorem gh_st_pointed_test (num : Gs_number_d J w T E)
    (lf : M.IsSetFunctionFromTo J L w w) (V : M.Domain) :
    GhBinaryTest Z w R θ (GhSTPointed Z w R T E V L) := by
  intro a b na nb
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_ex Z real ad dc th co
    (body:=fun x u => Gs_follows_d true w T E V (a x) u ∧ Re_d J L u (b x))
  exact gh_pc_and Z real ad dc th
    (gh_st_follows_test Z real ad dc th num V (gh_real_comp Z real na co.1) co.2.1)
    (gh_st_subsequence_test Z real ad dc th lf co.2.1 (gh_real_comp Z real nb co.1))

#print axioms gh_st_follows_test
#print axioms gh_st_subsequence_test
#print axioms gh_st_pointed_test
end UltimateL.Intro.RankMarker
