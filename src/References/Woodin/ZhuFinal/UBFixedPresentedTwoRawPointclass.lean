import UBFixedPresentedRawRoot
import ColumnPresentedNameTest
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2300000

/-- The two raw HC input charts are existentially named as actual
ordinal relations. The old possibly uncountable seed chart is
retained literally, and both raw numerical roots use the same
actual rank-zero representative. -/
def VpRawTwoChart (w R f g c F L:M.Domain) (φ:VpSmall 3 6) (s d e zero y a:M.Domain) : Prop :=
  ∃d₁,M.mem d₁ R∧∃e₁,M.mem e₁ R∧∃d₂,M.mem d₂ R∧∃e₂,M.mem e₂ R∧
    VpRawGraphPin w R f g c F L y d₁ false∧VpRawGraphPin w R f g c F L y e₁ true∧
    VpRawGraphPin w R f g c F L a d₂ false∧VpRawGraphPin w R f g c F L a e₂ true∧
    φ.realTruth R F L (fun i=>[s,zero,zero].get i) (fun i=>[d,e,d₁,e₁,d₂,e₂].get i)

theorem vp_raw_two_chart_pc {w R θ f g c F L:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (eq:GhBinaryTest Z w R θ (VpRankEq (M:=M) F)) (bits:VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    (diag:GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin (M:=M) w R f g c F L p d false))
    (edge:GhBinaryTest Z w R θ (fun p e=>VpRawGraphPin (M:=M) w R f g c F L p e true)) (φ:VpSmall 3 6) :
    VpNameTest Z w R θ (fun v:Fin 6→M.Domain=>VpRawTwoChart w R f g c F L φ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  let body (v:Fin 10→M.Domain):Prop:=
    VpRawGraphPin w R f g c F L (v 8) (v 3) false∧VpRawGraphPin w R f g c F L (v 8) (v 2) true∧
    VpRawGraphPin w R f g c F L (v 9) (v 1) false∧VpRawGraphPin w R f g c F L (v 9) (v 0) true∧
    φ.realTruth R F L (fun i=>[v 4,v 7,v 7].get i) (fun i=>[v 5,v 6,v 3,v 2,v 1,v 0].get i)
  have yes:VpNameTest Z w R θ body := by
    intro v names
    have graph:=vp_small_real_pointclass Z real ad dc th eq bits φ
      (fun x i=>[v x 4,v x 7,v x 7].get i) (fun x i=>[v x 5,v x 6,v x 3,v x 2,v x 1,v x 0].get i)
      (Fin.cases (names 4) (Fin.cases (names 7) (Fin.cases (names 7) (fun i=>i.elim0))))
      (Fin.cases (names 5) (Fin.cases (names 6) (Fin.cases (names 3) (Fin.cases (names 2) (Fin.cases (names 1) (Fin.cases (names 0) (fun i=>i.elim0)))))))
    exact gh_pc_and Z real ad dc th (diag (names 8) (names 3)) (gh_pc_and Z real ad dc th (edge (names 8) (names 2))
      (gh_pc_and Z real ad dc th (diag (names 9) (names 1)) (gh_pc_and Z real ad dc th (edge (names 9) (names 0)) graph)))
  let h₉:=vp_name_ex Z real ad dc th yes
  let h₈:=vp_name_ex Z real ad dc th h₉
  let h₇:=vp_name_ex Z real ad dc th h₈
  let h₆:=vp_name_ex Z real ad dc th h₇
  exact h₆

/-- Fix an arbitrary actual seed-chart packet, not necessarily OD.
The remaining two genuine real inputs are the raw HC names. -/
theorem vp_raw_two_chart_pinned_pc {w R θ f g c F L s d e zero:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (eq:GhBinaryTest Z w R θ (VpRankEq (M:=M) F)) (bits:VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    (diag:GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin (M:=M) w R f g c F L p d false))
    (edge:GhBinaryTest Z w R θ (fun p e=>VpRawGraphPin (M:=M) w R f g c F L p e true)) (φ:VpSmall 3 6)
    (sr:M.mem s R) (dr:M.mem d R) (er:M.mem e R) (zr:M.mem zero R) :
    GhBinaryTest Z w R θ (fun y a=>VpRawTwoChart w R f g c F L φ s d e zero y a) := by
  have test:=vp_raw_two_chart_pc Z real ad dc th eq bits diag edge φ
  have h₅:=vp_name_pin Z real ad dc th s sr test
  have h₄:=vp_name_pin Z real ad dc th d dr h₅
  have h₃:=vp_name_pin Z real ad dc th e er h₄
  have h₂:=vp_name_pin Z real ad dc th zero zr h₃
  intro y a yn an
  exact h₂ (fun x i=>[y x,a x].get i) (Fin.cases yn (Fin.cases an (fun i=>i.elim0)))

#print axioms vp_raw_two_chart_pc
#print axioms vp_raw_two_chart_pinned_pc
end UltimateL.RouteCol
