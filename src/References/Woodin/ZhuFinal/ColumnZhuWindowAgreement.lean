import ColumnZhuRankCommonRstar
import ColumnZhuActualRankTruth

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N:Structure.{0}} (NZ:N.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP NZ)
set_option maxHeartbeats 4000000

def zhuWindowInnerSlots:Fin 3→Term 5:=fun i=>[.bound 4,.bound 3,.newest].get i
theorem zhuWindowInnerSlots_closed:∀i,(zhuWindowInnerSlots i).freeSupport=[]:=by decide

/-- Only one fixed finite universally quantified truth law on a whole
actual high rank window. This is the appropriate statement to pull
back through a bad evaluated capture, rather than presuming its
unmoved inner semantics equals a further collapse. Slots w,a,deck,R. -/
noncomputable def zhuWindowAgreementFormula:Formula 1 4:=
  .forallE (.imp (fn0_m (.bound 1) (.bound 1) .newest)
    (.iff (zhuStableContinuationQuery_m (.bound 1) (.bound 2) .newest)
      (zhuStableInnerFormula.bind zhuWindowInnerSlots)))

theorem zhuWindowAgreementFormula_closed:zhuWindowAgreementFormula.FreeClosed:=by
  have fn:=fn0_m_freeClosed (.bound (1:Fin 5)) (.bound 1) (.newest : Term 5) rfl rfl rfl
  have outer:=zhuStableContinuationQuery_m_freeClosed (.bound (1:Fin 5)) (.bound 2) (.newest:Term 5) rfl rfl rfl
  have inner: (zhuStableInnerFormula.bind zhuWindowInnerSlots).FreeClosed:=
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ zhuWindowInnerSlots_closed _).mpr zhuStableInnerFormula_closed
  simpa only [zhuWindowAgreementFormula,Definitional.Formula.FreeClosed] using And.intro fn (And.intro outer inner)

include NZ in
theorem zhu_window_agreement_read (ρ:Env N 4):
    Formula.satisfies ρ zhuWindowAgreementFormula↔
      ∀u,Fn0_d (ρ.bound 0) (ρ.bound 0) u→
      (ZhuStableContinuationQuery NZ (ρ.bound 0) (ρ.bound 1) u↔
        Formula.satisfies (⟨fun i=>[ρ.bound 3,ρ.bound 2,u].get i,ρ.free⟩:Env N 3) zhuStableInnerFormula):=by
  simp only [zhuWindowAgreementFormula,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,fn0_sat_l NZ.1,zhuStableContinuationQuery_sat_l NZ,Formula.satisfies_bind]
  apply forall_congr'
  intro u
  have slots:(fun i=>(zhuWindowInnerSlots i).eval (ρ.push u))=(fun i:Fin 3=>[ρ.bound 3,ρ.bound 2,u].get i):=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact imp_congr_right fun _=>iff_congr Iff.rfl
    (Formula.closed_env_l _ zhuStableInnerFormula_closed slots)

#print axioms zhuWindowAgreementFormula_closed
#print axioms zhu_window_agreement_read
end UltimateL.RouteCol
