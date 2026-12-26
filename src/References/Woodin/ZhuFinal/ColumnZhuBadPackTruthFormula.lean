import ColumnZhuBadPackSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}}(Z:M.Models ZF)
set_option maxHeartbeats 3500000

/-- F, the actual finite-word space of the original certificate tree,
is retained as tenth class parameter even though the new BAD rank
formula itself does not need to quantify its elements. -/
noncomputable def zhuBadPackFormula10:Formula 1 10:=
  zhuBadPackExists_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
theorem zhuBadPackFormula10_closed:zhuBadPackFormula10.FreeClosed:=
  zhuBadPackExists_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuBadPackFormula10_read (ρ:Env M 10):
    Formula.satisfies ρ zhuBadPackFormula10↔Nonempty (ZhuBadRankPack Z
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7)
        (ρ.bound 9) (ρ.bound 8)):=by
  have h:Formula.satisfies ρ zhuBadPackFormula10↔ZhuBadPackExists Z
    (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8):=by
    simp only [zhuBadPackFormula10,zhuBadPackExists_sat_l Z]
    rfl
  exact h.trans (zhu_bad_pack_exists_read Z)

#print axioms zhuBadPackFormula10_read
end UltimateL.RouteCol
