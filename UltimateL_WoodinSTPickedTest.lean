import UltimateL_WoodinSTFibreOutput
import UltimateL_WoodinSTFinitePins

/-! Read the bounded selection formula in the original presented
pointclass, then put the literal two real arguments back. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H P F Y p Q T l h : M.Domain} {π : M.Domain → M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 3300000 in
theorem gh_st_picked_test (atls : GhSTAtlas Z w R θ H Y P F π)
    (wh : M.mem w H) (ph : M.mem p H) (qh : M.mem Q H) (tree : M.mem T H)
    (lh : M.mem l H) (hh : M.mem h H) (all : M.MemberSubset R H) :
    GhBinaryTest Z w R θ (GhSTPickedReal (M:=M) H w p Q T l h) := by
  have inc := atls.map.transitive _ atls.hull
  apply gh_st_literal_binary Z real ad dc th atls.map atls.edge
    (fun x xr => inc x (all x xr)) atls.rows π atls.read
  intro a b na nb
  let args (j : Fin 4) := [Q,T,l,h].get j
  have ay : ∀ i, M.mem (args i) Y :=
    Fin.cases (inc _ qh) (Fin.cases (inc _ tree) (Fin.cases (inc _ lh)
      (Fin.cases (inc _ hh) (fun i => i.elim0))))
  apply gh_st_pin_values Z real ad dc th atls args ay (fun z q =>
    GhSTPickedReal (M:=M) H w p (q 0) (q 1) (q 2) (q 3) (π (a z)) (π (b z)))
  intro u q nu nq
  let φ : Formula 1 9 := ghSTPickedReal_m (.bound 0) (.bound 2) (.bound 1) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
  have cl : φ.FreeClosed := ghSTPickedReal_m_freeClosed _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have del : φ.IsDelta0 := gh_st_output_delta ..
  let v (z : M.Domain) (i : Fin 6) := [q z 0,q z 1,q z 2,q z 3,a (u z),b (u z)].get i
  have nv : GhVariables (M:=M) w v := Fin.cases (nq 0) (Fin.cases (nq 1) (Fin.cases (nq 2)
    (Fin.cases (nq 3) (Fin.cases (gh_real_comp Z real na nu)
      (Fin.cases (gh_real_comp Z real nb nu) (fun i => i.elim0))))))
  apply gh_pc_congr Z (gh_st_delta_parameters Z real ad dc th atls ph wh (n:=6) φ cl del v nv)
  intro z _
  exact ghSTPickedReal_sat_l Z (ghSTPinEnv (M:=M) H p w (fun i => π (v z i))) (.bound 0)
    (.bound 2) (.bound 1) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)

#print axioms gh_st_picked_test
end UltimateL.Intro.RankMarker
