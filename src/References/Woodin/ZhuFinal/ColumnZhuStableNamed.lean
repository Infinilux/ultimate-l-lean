import ColumnVpPrikryFormulaName
import ColumnZhuFixedWitnessDefinition
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

/-- The actual forcing names for a checked ordinal, checked WHOLE
trace, checked certificate parameter packet, and a generic-real name.
The supplied four-variable formula tests whole trace equality. -/
def ZhuStableForce (φ:Formula 1 4) (P L b p τ a β E:M.Domain):Prop :=
  ∃ q c v,Check_d M b β q∧Check_d M b E c∧Check_d M b a v∧
    Forces_d M P L P φ ⟨fun i=>[q,c,v,τ].get i,fun _=>P⟩ p

noncomputable def zhuStableForceFormula (φ:Formula 1 4):Formula 1 8 :=
  .existsE (.existsE (.existsE
    (.conj (check_m (.bound 5) (.bound 9) (.bound 2))
      (.conj (check_m (.bound 5) (.bound 10) (.bound 1))
        (.conj (check_m (.bound 5) (.bound 8) .newest)
          (force_at_m φ (fun i=>([.bound 2,.bound 1,.newest,.bound 7]:List (Term 11)).get i)
            (.bound 3) (.bound 4) (.bound 3) (.bound 6)))))))

theorem zhuStableForceFormula_closed (φ:Formula 1 4) (hc:φ.FreeClosed):
    (zhuStableForceFormula φ).FreeClosed:=by
  simp only [zhuStableForceFormula,Definitional.Formula.FreeClosed]
  exact ⟨check_m_freeClosed _ _ _ rfl rfl rfl,check_m_freeClosed _ _ _ rfl rfl rfl,
    check_m_freeClosed _ _ _ rfl rfl rfl,
    force_at_closed_l _ _ _ _ _ _ hc
      (fun i=>Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) i) rfl rfl rfl rfl⟩

include Z in
theorem zhuStableForceFormula_read (φ:Formula 1 4) (hc:φ.FreeClosed) (ρ:Env M 8):
    Formula.satisfies ρ (zhuStableForceFormula φ)↔
    ZhuStableForce φ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7):=by
  simp only [zhuStableForceFormula,ZhuStableForce,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    check_sat_l M Z.1,force_at_sat_l]
  apply exists_congr;intro q;apply exists_congr;intro c;apply exists_congr;intro v
  apply and_congr_right;intro _;apply and_congr_right;intro _;apply and_congr_right;intro _
  exact forces_env_l Z.1 _ hc _ _ (fun i=>Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) i) _

def ZhuStableCandidate (φ:Formula 1 4) (P L b p τ a R x f g β E:M.Domain):Prop:=
  M.IsOrdinal β∧ZhuFixedWitness E R x f g∧ZhuStableForce φ P L b p τ a β E

noncomputable def zhuStableCandidateFormula (φ:Formula 1 4):Formula 1 12:=
  .conj (KP.ord0_m (.bound 10))
    (.conj (zhuFixedWitness_m (.bound 11) (.bound 6) (.bound 7) (.bound 8) (.bound 9))
      ((zhuStableForceFormula φ).bind
        (fun i=>([.bound 0,.bound 1,.bound 2,.bound 3,.bound 4,.bound 5,.bound 10,.bound 11]:List (Term 12)).get i)))

theorem zhuStableCandidateFormula_closed (φ:Formula 1 4) (hc:φ.FreeClosed):
    (zhuStableCandidateFormula φ).FreeClosed:=by
  exact ⟨KP.ord0_m_freeClosed _ rfl,zhuFixedWitness_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i=>Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
       (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))) i) _).mpr (zhuStableForceFormula_closed φ hc)⟩

include Z in
theorem zhuStableCandidateFormula_read (φ:Formula 1 4) (hc:φ.FreeClosed) (ρ:Env M 12):
    Formula.satisfies ρ (zhuStableCandidateFormula φ)↔
    ZhuStableCandidate φ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)
      (ρ.bound 10) (ρ.bound 11):=by
  simp only [zhuStableCandidateFormula,ZhuStableCandidate,Formula.satisfies_conj_iff,
    KP.ord0_sat_l K,zhuFixedWitness_sat_l Z.1,Formula.satisfies_bind,zhuStableForceFormula_read Z φ hc]
  rfl

#print axioms zhuStableForceFormula_read
#print axioms zhuStableCandidateFormula_read
end UltimateL.RouteCol
