import UltimateL_WoodinRelativizedSeed
import UltimateL_CaptureSeed
import YesMetaZFC.Model.Forcing.Embedding.Rank

/-! # Actual elementary forcing lift between the two seed ranks

The condition carrier and its entire ordinary ground powerset are
small below the critical point. This is exactly enough to prove
that the pushed generic is generic over the realized j(T)-rank and
to lift the rank-restricted elementary map on actual name quotients.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem seed_power_image {δ T : M.Domain} {s : N.Domain} {j : M.Domain → N.Domain}
    (seed : UltimateL.CaptureModel.Seed CM CN δ T j s)
    {P A : M.Domain} (pow : M.IsPowerSetOf A P) : N.IsPowerSetOf (j A) (j P) := by
  let env : Env M 2 := ⟨Fin.cases A (fun _ => P),fun _ => A⟩
  let out := image_env_l j env
  exact (Formula.satisfies_isPowerSet_iff out (.bound 0) (.bound 1)).mp
    ((seed.el _ (Formula.isPowerSet_freeClosed _ _ rfl rfl) env out (fun _ => rfl)).mpr
      ((Formula.satisfies_isPowerSet_iff env (.bound 0) (.bound 1)).mpr pow))

/-- Lift the actual restricted map D→E through literal ground-small
forcing. It constructs, rather than assumes, the target generic and
the elementary lift together with the checked j-square. -/
theorem relativized_seed_small_stage_lift
    {δ T : M.Domain} {s : N.Domain} {j : M.Domain → N.Domain}
    (seed : UltimateL.CaptureModel.Seed CM CN δ T j s)
    (tr : M.TransitiveSet T) (tj : N.TransitiveSet (j T))
    (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
    (ZD : (rt_model_l T nT).Models ZF) (ZE : (rt_model_l (j T) nJ).Models ZF)
    {P R z : (rt_model_l T nT).Domain} (O : Cond_order_d (rt_model_l T nT) P R z)
    (smallP : M.CardinalLess I P.val δ)
    {A : M.Domain} (pow : M.IsPowerSetOf A P.val) (aT : M.mem A T)
    (smallA : M.CardinalLess I A δ)
    {G : (rt_model_l T nT).Domain → Prop} (gen : Generic_d (rt_model_l T nT) P R z G) :
    let D := rt_model_l T nT
    let E := rt_model_l (j T) nJ
    let jt : D.Domain → E.Domain := fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let H := Em_generic_d jt G
    let F := extension_l D ZD P R z G
    let K := extension_l E ZE (jt P) (jt R) (jt z) H
    Generic_d E (jt P) (jt R) (jt z) H ∧
    ∃ lift : F.Domain → K.Domain,
      Elementary F K lift ∧
      (∀ t x, Qval_d D P R z G t x → Qval_d E (jt P) (jt R) (jt z) H (jt t) (lift x)) ∧
      ∃ (d : D.Domain → F.Domain) (e : E.Domain → K.Domain),
        (∀ x, Gval_d D P R z G x (d x)) ∧
        (∀ y, Gval_d E (jt P) (jt R) (jt z) H y (e y)) ∧
        ∀ x, lift (d x) = e (jt x) := by
  intro D E jt H F K
  have rel : Elementary D E jt := elementary_actual_rank_restriction Z ZN seed.el nT nJ
  have pe : Pe_d jt :=
    fun φ fc ρ => (rel φ fc ρ (image_env_l jt ρ) (fun _ => rfl)).symm
  have carrier y (hy : E.mem y (jt P)) : ∃ x, D.mem x P ∧ jt x = y := by
    obtain ⟨x,hx,eq⟩ := (seed.full P.val smallP y.val).mp hy
    exact ⟨⟨x,tr _ P.property _ hx⟩,hx,Subtype.ext eq⟩
  have subsets B (sub : E.MemberSubset B (jt P)) : ∃ A', jt A' = B := by
    have sb : N.MemberSubset B.val (j P.val) :=
      fun x hx => sub ⟨x,tj _ B.property _ hx⟩ hx
    obtain ⟨C,hC,eq⟩ := (seed.full A smallA B.val).mp
      ((seed_power_image seed pow B.val).mpr sb)
    exact ⟨⟨C,tr _ aT _ hC⟩,Subtype.ext eq⟩
  have target : Generic_d E (jt P) (jt R) (jt z) H :=
    em_generic_l ZD.1 (ZF.modelsKP ZE) jt pe gen carrier subsets
  have O' := em_order_l ZD.1 ZE.1 jt pe O
  have accept x (hG : G x) : H (jt x) := ⟨x,hG,rfl⟩
  let lift : F.Domain → K.Domain := em_lift_l ZD.1 ZE.1 jt pe accept (P := P) (R := R) (z := z)
  refine ⟨target,lift,?_,fun _ _ => em_lift_value_l ZD.1 ZE.1 jt pe accept,?_⟩
  · intro n φ fc ρ τ agree
    exact (Formula.closed_env_l φ fc (funext agree)).trans
      (em_lift_elementary_l ZD ZE jt pe accept O gen target φ fc ρ).symm
  · obtain ⟨p,hp⟩ := gen.inhabited
    obtain ⟨d,e,hd,he,eq⟩ := em_lift_ground_l ZD ZE jt pe accept O gen target hp
    exact ⟨d,e,fun x => (gval_check_map_l O ZD gen hp d hd x (d x)).mpr rfl,
      fun y => (gval_check_map_l O' ZE target (accept p hp) e he y (e y)).mpr rfl,eq⟩

#print axioms relativized_seed_small_stage_lift

end UltimateL.Intro.WeakCollapse
