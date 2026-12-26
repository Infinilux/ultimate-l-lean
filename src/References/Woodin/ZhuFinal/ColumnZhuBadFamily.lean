import ColumnZhuBadShell
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem zhu_bad_family (φ:Formula 1 4) (hc:φ.FreeClosed)
    (ω χ V X Q T σ a D:M.Domain) :
    ∃ C,∀ N,M.mem N C↔ZhuBadShell Z φ hc ω χ V X Q T σ a D N := by
  obtain_dep ⟨P,pow⟩:=ZF.exists_powerSet Z X
  let ρ:Env M 9:=⟨fun i=>[D,a,σ,T,Q,X,V,χ,ω].get i,fun _=>X⟩
  let ψ:UnarySchema 9:={code:=closedₛ[zhu_bad_shell_m_freeClosed φ hc _ _ _ _ _ _ _ _ _ _ hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] zhu_bad_shell_m φ hc (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨C,sep⟩:=ZF.separation_exists_d Z ψ ρ P
  have law N : ψ.denote ρ N ↔ ZhuBadShell Z φ hc ω χ V X Q T σ a D N :=
    readₛ zhu_bad_shell_sat_l Z φ hc (ρ.push N) ..
  exact ⟨C,fun N=>(sep N).trans ((and_congr_right fun _=>law N).trans
    ⟨And.right,fun h=>⟨(pow N).mpr h.1,h⟩⟩)⟩

#print axioms zhu_bad_family
end YesMetaZFC.SetTheory.Stationary
