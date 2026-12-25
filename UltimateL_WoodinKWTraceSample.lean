import UltimateL_WoodinKWGroundOD
import UltimateL_WoodinKWPointAlgebra

/-! Recover the image of the whole old real trace of a degree as one
OD(p) sample in the exterior, without naming a representative. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 220000
open LargeCardinal Pmax

set_predicate GhKWSample / ghKWSample_m (Y R d X) in M using Z.1 :=
  ⟪∀ a, a ∈ X ↔ a ∈ R ∧ ∃ x ∈ d, GhKWBelow(Y,x,a)⟫

include Z in
theorem gh_kw_sample_of_trace {Y R d X x : M.Domain} (xr : M.mem x R)
    (label : GhKWClass (M:=M) Y R x d) (trace : GhKWTrace (M:=M) Y R x X) :
    GhKWSample (M:=M) Y R d X := by
  have refl := gh_kw_below_refl Z Y x
  intro a
  refine (trace a).trans (and_congr_right fun _ =>
    ⟨fun h => ⟨x,(label x).mpr ⟨xr,refl,refl⟩,h⟩,?_⟩)
  rintro ⟨y,yd,rel⟩
  exact gh_kw_below_trans Z ((label y).mp yd).2.1 rel

include Z in
theorem gh_kw_sample_definition {Y R d X : M.Domain} (sample : GhKWSample (M:=M) Y R d X) :
    let φ : UnarySchema 3 := ⟨closedₛ ghKWSample_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env M 3 := ⟨fun i => [Y,R,d].get i,fun _ => Y⟩
    ∀ X', φ.denote ρ X' ↔ X'=X := by
  intro φ ρ X'
  have rd : φ.denote ρ X' ↔ GhKWSample (M:=M) Y R d X' := by
    simp only [φ,schema_eval,ghKWSample_sat_l Z]
    rfl
  exact rd.trans ⟨fun h => Z.1.eq_of_same_members X' X fun a => (h a).trans (sample a).symm,
    fun eq => eq.symm ▸ sample⟩

include Z in
theorem gh_kw_path_degree_od {p Y t w D i d : M.Domain} (pair : KPair_d M p Y t)
    (hw : M.IsOmega w) (ft : Fn0_d w D t) (hit : Rd_entry_d i d t) : Ob_d p d := by
  have ot := (ob_pair_components_l Z p (ob_parameter_l Z p) pair).2
  have oi := ob_ordinal_l Z p ((hw.isOrdinal K).mem (ft.bound_l hit).1)
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun j => [i,t].get j,fun _ => t⟩
  apply ob_closed_l Z p φ ρ (Fin.cases oi (Fin.cases ot (fun j => j.elim0)))
  intro u
  have law : φ.denote ρ u ↔ Rd_entry_d i u t := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact law.trans ⟨fun h => (fn0_function_l K ft).1.2 i u d h hit,fun eq => eq.symm ▸ hit⟩

include Z in
theorem gh_kw_sample_od {N : Structure.{0}} (W : N.Models ZF) (j : FullMap M N)
    (im : Im_d j.map) {Y R d X T w D : M.Domain} {p t : N.Domain}
    (seed : Seed (M:=M) Y R T) (all : ∀ a, La_d T a)
    (real : Baire_d (kp_pair_l (ZF.modelsKP W)) (j.map w) (j.map R))
    (pair : KPair_d N p (j.map Y) t) (ft : Fn0_d (j.map w) (j.map D) t)
    {i : M.Domain} (hit : Rd_entry_d (j.map i) (j.map d) t)
    (sample : GhKWSample (M:=M) Y R d X) : Ob_d p (j.map X) := by
  have yod := (ob_pair_components_l W p (ob_parameter_l W p) pair).1
  have rod := ob_of_od_l W p (gh_baire_od W real)
  have dod := gh_kw_path_degree_od W pair real.1 ft hit
  have sd := seed.image W Z im
  have ot := gh_kw_seed_od W yod rod sd
  let φ : UnarySchema 3 := ⟨closedₛ ghKWSample_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun k => [Y,R,d].get k,fun _ => Y⟩
  exact gh_kw_ground_definition W Z j im all sd.transitive ot φ ρ
    (Fin.cases yod (Fin.cases rod (Fin.cases dod (fun k => k.elim0))))
    (gh_kw_sample_definition Z sample)

#print axioms gh_kw_sample_of_trace
#print axioms gh_kw_sample_od
end UltimateL.Intro.RankMarker
