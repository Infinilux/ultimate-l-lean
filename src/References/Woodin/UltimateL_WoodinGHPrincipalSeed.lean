import UltimateL_WoodinGHSeedCone
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! A least signed continuous degree of real-set parameters supporting
an actual fixed formula. Only the set of *seeds* is minimized; minimizing
the codes of graphs instead would be strictly stronger than needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_rt_solution_seed_family (R x f g : M.Domain) (p : Rt_form_m 3) :
    ∃ C, ∀ B, M.mem B C ↔ M.MemberSubset B R ∧
      ∃ S E, Seed (M:=M) B R S ∧ La_d S E ∧ M.MemberSubset E R ∧
        Rt_truth_d E R p (fun i => [x,f,g].get i) := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  let t : Fin 3 → Term 5 := fun j => [.bound 2,.bound 3,.bound 4].get j
  let ψ : UnarySchema 4 := ⟨Definitional.ClosedFormula.of_open (rt_lower_m p .newest (.bound 1) t)
    (rt_lower_closed_l p .newest (.bound 1) t rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))⟩
  let ρ : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  obtain ⟨D,sol⟩ := ZF.separation_exists_d Z ψ ρ P
  have law E : M.mem E D ↔ M.MemberSubset E R ∧ Rt_truth_d E R p (fun i => [x,f,g].get i) := by
    have eq : (fun j => (t j).eval (ρ.push E)) = fun j => [x,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    refine (sol E).trans (and_congr (pow E) ?_)
    simp only [ψ,schema_eval,Definitional.ClosedFormula.erase_of_open]
    exact (rt_lower_sat_l Z.1 p (ρ.push E) .newest (.bound 1) t).trans
        (Iff.of_eq (congrArg (Rt_truth_d E R p) eq))
  obtainₛ C,mem := ⟪B ∈ P | ∃ S E q, pair_sat_l(q,B,R) ∧ tc_sat_l(q,S) ∧
    la_sat_l(S,E) ∧ E ∈ D⟫
  refine ⟨C,fun B => (mem B).trans (and_congr (pow B) ?_)⟩
  exact ⟨fun ⟨S,E,q,pair,tc,named,ed⟩ => ⟨S,E,⟨q,pair,tc⟩,named,(law E).mp ed⟩,
    fun ⟨S,E,⟨q,pair,tc⟩,named,yes⟩ => ⟨S,E,q,pair,tc,named,(law E).mpr yes⟩⟩

set_option maxHeartbeats 1700000 in
theorem gh_principal_seed_for_formula {w R θ x f g I E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    ∃ A U, M.MemberSubset A R ∧ Seed (M:=M) A R U ∧ GhNamedOriginalRoot Z R θ U x φ ∧
      ∀ B S, M.MemberSubset B R → Seed (M:=M) B R S →
      (GhNamedOriginalRoot Z R θ S x φ ↔ GhSignedReducible Z R I A B) ∧
      (GhSignedReducible Z R I A B ↔ La_d S A) := by
  obtain ⟨C,mem⟩ := gh_rt_solution_seed_family Z R x f g (ghTraceReal φ cl)
  obtain ⟨D,d⟩ := seed_exists Z E R
  obtain ⟨A,ac,least⟩ := mn C (fun B bc => ((mem B).mp bc).1)
    ⟨E,(mem E).mpr ⟨er,D,E,d,d.contains_left Z,er,yes⟩⟩
  obtain ⟨ar,U,F,u,named,fr,pass⟩ := (mem A).mp ac
  have root := gh_actual_named_original_root Z real dc th ar u xr idx fr named φ cl pass
  refine ⟨A,U,ar,u,root,fun B S br t => ?_⟩
  have start : GhNamedOriginalRoot Z R θ S x φ → GhSignedReducible Z R I A B := by
    intro r
    obtain ⟨Y,yr,ys,ok⟩ := (gh_named_original_root_iff_alternative_graph Z real dc th br t xr idx φ cl).mp r
    exact least B ((mem B).mpr ⟨br,S,Y,t,ys,yr,ok⟩)
  have move := fun (red : GhSignedReducible Z R I A B) => gh_real_set_in_seed_of_signed Z real finite t ar red
  have finish := fun (as' : La_d S A) => gh_named_root_mono Z t as' u root
  exact ⟨⟨start,fun h => finish (move h)⟩,⟨move,fun h => start (finish h)⟩⟩

#print axioms gh_rt_solution_seed_family
#print axioms gh_principal_seed_for_formula
end UltimateL.Intro.RankMarker
