import ColumnDirectFactorCollapse
import ColumnGroundTruthAtoms
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

theorem vp_mu_large_and {D U:M.Domain} {A B:M.Domain→Prop}
    (ultra:IsFilter_d (ℳ:=M) D U):
    GroundLarge (M.mem · U) (fun x=>A x∧B x) ↔ GroundLarge (M.mem · U) A∧GroundLarge (M.mem · U) B := by
  constructor
  · rintro ⟨p,pu,read⟩
    exact ⟨⟨p,pu,fun x xp=>(read x xp).1⟩,⟨p,pu,fun x xp=>(read x xp).2⟩⟩
  · rintro ⟨⟨p,pu,ap⟩,⟨q,qu,bq⟩⟩
    obtain ⟨r,ru,rp,rq⟩:=ultra.2.2.2 p q pu qu
    exact ⟨r,ru,fun x xr=>⟨ap x (rp x xr),bq x (rq x xr)⟩⟩

include Z in
theorem vp_mu_large_not {D U:M.Domain} {A:M.Domain→Prop}
    (ultra:Maximal_d (ℳ:=M) D U) (code:∃B,∀x,M.mem x B↔M.mem x D∧A x):
    GroundLarge (M.mem · U) (fun x=>¬A x) ↔ ¬GroundLarge (M.mem · U) A := by
  constructor
  · rintro ⟨p,pu,pa⟩ ⟨q,qu,qa⟩
    obtain ⟨r,ru,rp,rq⟩:=ultra.1.2.2.2 p q pu qu
    obtain ⟨x,xr⟩:=ultra.2.1 r ru
    exact pa x (rp x xr) (qa x (rq x xr))
  · intro no
    obtain ⟨B,br⟩:=code
    obtainₛ P,pw:=⟪𝒫(D)⟫
    obtainₛ C,cr:=⟪x∈D | x∉B⟫
    rcases maximal_decides_d K pw ultra (fun x xb=>((br x).mp xb).1) cr with bu|cu
    · exact (no ⟨B,bu,fun x xb=>((br x).mp xb).2⟩).elim
    · exact ⟨C,cu,fun x xc yes=>((cr x).mp xc).2 ((br x).mpr ⟨((cr x).mp xc).1,yes⟩)⟩

#print axioms vp_mu_large_and
#print axioms vp_mu_large_not
end UltimateL.RouteCol

