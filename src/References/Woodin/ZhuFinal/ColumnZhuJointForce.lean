import ColumnZhuStableNamed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z

/-- For each condition below p it suffices that ONE actual generic
extension (e.g. a joint generic of two models) makes the full fixed
formula true. This is genuine forcing, not an assertion about a
particular chosen generic or merely separate forced bits. -/
theorem zhu_force_from_joint_supply {P L p:M.Domain} {n:Nat}
    (O:Cond_order_d M P L P)(pp:M.mem p P)
    (φ:Formula 1 n)(cl:φ.FreeClosed)(ρ:Env M n)
    (names:∀i,Name_d M P (ρ.bound i))
    (supply:∀q,Below_d M P L P q p→∃G:M.Domain→Prop,
      ∃ _h:Generic_d M P L P G,G q∧
        ∃ η:Env (extension_l M Z P L P G) n,
          (∀i,Qval_d M P L P G (ρ.bound i) (η.bound i))∧Formula.satisfies η φ):
    Forces_d M P L P φ ρ p:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨q,qp,neg⟩:=regular_neg_witness_l (forces_closed_regular_l O Z φ cl ρ names)
    pp (fun h=>KP.mem_irrefl_d K P (h ▸ pp)) no
  obtain ⟨G,gen,qg,η,val,ok⟩:=supply q qp
  have bad:Formula.satisfies η (.neg φ):=
    (forcing_closed_truth_l Z O gen (.neg φ) cl ρ η val).mp
      ⟨q,qg,(forces_neg_l Z.1 φ ρ q).mpr neg⟩
  exact (Formula.satisfies_neg_iff η φ).mp bad ok

#print axioms zhu_force_from_joint_supply
end UltimateL.RouteCol
