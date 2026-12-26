import ColumnZhuBGInclusion

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

/-- Every object of the actual old bounded generic extension belongs
literally to the evaluated target, not just the real values.  Its name
support is counted in the true ambient model, not in the old rank.
Transitivity of the complete background range fixes the collapse. -/
theorem zhu_bg_eval_include
    {w χ H E U FU D Q R K : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (B : ZhuBGValues CM D Q R K)
    (de : M.MemberSubset D E) (dc : M.CardinalLessOrEqual I D w)
    (ke : M.mem K E) (ui : Mc_iso_d E U FU)
    (uread : ∀ x y,Rd_entry_d x y FU↔M.mem x E∧Mc_value_d E x y) :
    M.MemberSubset B.base.Y E∧M.MemberSubset B.base.Y U := by
  have ye : M.MemberSubset B.base.Y E := by
    intro y hy
    obtain ⟨S,τ,sd,ts,supp,val⟩ := B.mem_value CM hy
    obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (B.base.transitive S sd)
    obtain ⟨g,gi⟩:=dc
    have sc := ZF.exists_compositionInjection Z I fi gi
    exact zhu_eval_named_value CM hw reg above hH hn EH wit ke (de S sd)
      (de τ (B.base.transitive S sd τ ts)) sc val
  refine ⟨ye,?_⟩
  intro y hy
  obtain ⟨z,zU,yz⟩ := ui.function.2.1 y (ye y hy)
  exact (mc_fixed_transitive_l (ZF.models_kpi_l Z) B.base.Ytr ye hy ((uread y z).mp yz).2).symm ▸ zU

#print axioms zhu_bg_eval_include
end UltimateL.RouteCol
