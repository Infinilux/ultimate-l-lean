import UltimateL_WoodinKWSeedCopy
import UltimateL_WoodinGHLarsonDegreeCollection
import UltimateL_WoodinGHKWDegrees

/-! Relativize an old OD evaluation *inside the old universe*.  This
does not identify old and exterior HOD, or assume either reflection
or a preservation lemma for the full power set of any ordinal. -/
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

variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "NI" => kp_pair_l (ZF.modelsKP W)

include Z in
theorem gh_kw_seed_od {p Y R T : M.Domain} (oy : Ob_d p Y) (orr : Ob_d p R)
    (seed : Seed (M:=M) Y R T) : Ob_d p T := by
  obtain ⟨a,h,tc⟩ := seed
  have oa : Ob_d p a := by
    let φ : UnarySchema 2 := ⟨closedₛ pair0_m .newest (.bound 1) (.bound 2)⟩
    let ρ : Env M 2 := ⟨Fin.cases Y (fun _ => R),fun _ => Y⟩
    refine ob_closed_l Z p φ ρ (Fin.cases oy (fun _ => orr)) (fun b => ?_)
    apply (UnarySchema.read_open _ _ ρ b).trans
    exact (pair0_sat_l Z.1 (ρ.push b) .newest (.bound 1) (.bound 2)).trans
      ⟨fun g => Z.1.eq_of_same_members b a (fun t => (g t).trans (h t).symm),fun eq => eq.symm ▸ h⟩
  let φ : UnarySchema 1 := ⟨closedₛ tc_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  refine ob_closed_l Z p φ ρ (fun _ => oa) (fun b => ?_)
  apply (UnarySchema.read_open _ _ ρ b).trans
  exact (tc_sat_l (ρ.push b) (.bound 1) .newest).trans
    ⟨fun g => tc_unique_l Z.1 g tc,fun eq => eq.symm ▸ tc⟩

include Z W in
theorem gh_kw_ground_definition (j : FullMap N M) (im : Im_d j.map)
    {T : N.Domain} (all : ∀ a : N.Domain, La_d T a) (tr : M.TransitiveSet (j.map T))
    {p : M.Domain} (ot : Ob_d p (j.map T)) {n : Nat} (φ : UnarySchema n)
    (ρ : Env N n) (named : ∀ i, Ob_d p (j.map (ρ.bound i)))
    {X : N.Domain} (unique : ∀ y, φ.denote ρ y ↔ y=X) : Ob_d p (j.map X) := by
  let H := relativeModel Z (j.map T)
  obtain ⟨e,onto,agree,_⟩ := gh_kw_generated_copy Z W j im all
  let τ : Env M n := image_env_l j.map ρ
  have inc (i) : La_d (j.map T) (τ.bound i) := by
    change La_d (j.map T) (j.map (ρ.bound i))
    rw [← agree (ρ.bound i)]
    exact (e.map (ρ.bound i)).property
  let η : Env H n :=
    ⟨fun i => ⟨τ.bound i,inc i⟩,fun _ => ⟨j.map T,la_seed_l _ (ZF.models_kpi_l Z)⟩⟩
  have truth (y : N.Domain) : φ.denote ρ y ↔ φ.denote η (e.map y) := by
    rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
    refine (formula_image_l e.map onto (fun _ _ => e.mem.symm) φ.code.erase (ρ.push y)).trans ?_
    apply Formula.closed_env_l _ φ.code.closed
    apply funext
    exact Fin.cases rfl (fun i => Subtype.ext (agree (ρ.bound i)))
  let ψ : UnarySchema (n+1) := ⟨(ghLarsonAtClassSchema φ).code⟩
  apply ob_closed_l Z p ψ (τ.push (j.map T)) (Fin.cases ot named)
  intro B
  change (ghLarsonAtClassSchema φ).denote τ (j.map T) B ↔ B = j.map X
  rw [gh_larson_class_value_iff Z φ τ tr inc]
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨y,eq⟩ := onto (⟨B,h⟩ : H.Domain)
    have yx := (unique y).mp ((truth y).mpr (eq.symm ▸ b))
    exact (congrArg Subtype.val eq).symm.trans ((agree y).trans (congrArg j.map yx))
  · rintro rfl
    have h : La_d (j.map T) (j.map X) := (agree X) ▸ (e.map X).property
    refine ⟨h,?_⟩
    have eq : (⟨j.map X,h⟩ : H.Domain) = e.map X := Subtype.ext (agree X).symm
    exact eq.symm ▸ (truth X).mp ((unique X).mpr rfl)

#print axioms gh_kw_seed_od
#print axioms gh_kw_ground_definition
end UltimateL.Intro.RankMarker
