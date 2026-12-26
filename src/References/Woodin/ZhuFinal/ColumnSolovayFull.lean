import ColumnSolovaySyntax
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! Ambient existence of the Solovay witness selector: actual
constructibility from the empty generator supplies ordinal+one-real
definition. This lemma uses ZF only (apart from the given OD fact
and Baire coding), not a scale or a basis axiom. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def env {M : Structure.{0}} (e R x f g p d : M.Domain) : Env M 6 :=
  ⟨fun i => [e,R,x,f,g,p].get i,fun _ => d⟩

theorem row_global (ψ : Rt_form_m 3) (e R x f g p d q E : M.Domain) :
    RowTruth ψ (env e R x f g p d) q E ↔ M.IsOrdinal q ∧ M.MemberSubset E R ∧
      GhValue Z q e p E ∧ Rt_truth_d E R ψ (fun i => [x,f,g].get i) := by
  simp only [RowTruth,row,Formula.satisfies_conj_iff,KP.ord0_sat_l K,Formula.satisfies_subset_iff,
    ghValue_sat_l Z Z.1,rt_lower_sat_l Z.1]
  have a : (fun i : Fin 3 => (Term.bound ⟨i.val+4,by omega⟩).eval
      (((env e R x f g p d).push q).push E)) = (fun i => [x,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  rw [a]
  rfl

theorem root_read {M : Structure.{0}} (ρ : Env M 6) :
    Formula.satisfies ρ root ↔ Formula.satisfies
      (⟨fun _ => ρ.bound 2,fun _ => ρ.bound 2⟩ : Env M 1) (gh_raw_od_m decode) := by
  rw [root,Formula.satisfies_rename]
  exact Formula.closed_env_l _ (gh_raw_od_closed decode decode_closed) rfl

theorem ambient_good {w R e S x f g E : M.Domain}
    (real : Baire_d J w R) (er : M.MemberSubset e R) (seed : Seed (M:=M) e R S)
    (all : ∀ y, La_d S y) (od : Od_d x) (ψ : Rt_form_m 3)
    (sub : M.MemberSubset E R) (hit : Rt_truth_d E R ψ (fun i => [x,f,g].get i)) :
    ∃ p, M.mem p R ∧ Formula.satisfies (env e R x f g p S) (good ψ) := by
  obtain ⟨q,p,oq,pr,value⟩ := gh_one_real_parameter Z real er seed (all E)
  refine ⟨p,pr,(good_read ψ _).mpr ⟨(root_read _).mpr (gh_decode_at_od Z od),q,E,?_⟩⟩
  refine ⟨(row_global Z ψ e R x f g p S q E).mpr ⟨oq,sub,value,hit⟩,?_⟩
  intro F ff
  have v := ((row_global Z ψ e R x f g p S q F).mp ff).2.2.1
  obtain rfl := gh_read_value_unique Z v value
  exact fun _ => Iff.rfl

#print axioms ambient_good
end EmptyBasis
end UltimateL.Intro.RankMarker
