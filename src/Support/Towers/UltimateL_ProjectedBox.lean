import UltimateL_CollapsedArithmetic
import UltimateL_DirectedSealing
import UltimateL_CaptureDirected

/-!
# The positive direction of §2.1

On the low forcing of §2.6, the directed closure required by a forcing
box is derived for either tower. The forcing theorem then gives the
actual Π₂ sentence in V[H]. Ground values and matching parameters are
compared through the maps into V[K], never by identifying quotient types.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro

universe u
variable {D : Structure.{u}} {a : Parameters D}
  {P R T κ b : D.Domain} {K : D.Domain → Prop}
  (C : D.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- κ is the original ordinal at which the box is interpreted in D.
It is not the critical point of any embedding into the quotient. -/
def ClosureAt (a : Parameters D) (κ : D.Domain) : Prop :=
  (a.kind = .full → κ = a.delta) ∧
  (a.kind = .countable → D.IsCardinalSuccessor I κ a.omega)

theorem lower_directed (A : a.RankData I) (lower : a.Lower I T P R)
    (bound : ClosureAt C a κ) : DirectedClosed C P R P κ := by
  intro α lt _ F fam
  have fn := fam.1
  obtainₛ B, read := ⟪x ∈ P | ∃ i ∈ α, entry_sat_l(i, x, F)⟫
  have hit (i x) (h : D.PairMember I i x F) : D.mem x B :=
    (read x).mpr ⟨fn.output_mem_of_pairMember h,i,fn.input_mem_of_pairMember h,h⟩
  have fnB : D.IsSetFunctionFromTo I F α B := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hi
    obtain ⟨x,_,h⟩ := fn.2.2 i hi
    exact ⟨x,hit i x h,h⟩
  have onto : D.IsSetSurjectiveOnto I F α B := fun x hx => ((read x).mp hx).2
  have small : Small I a.kind a.omega a.delta B := by
    cases eq : a.kind with
    | full =>
      have ax : D.mem α a.delta := (bound.1 eq) ▸ lt
      exact strict_of_bound Z A.regular.isCardinal ax
        (ZF.ordinal_image_bound_l I Z (A.regular.isCardinal.1.mem ax)
          (ZF.exists_inclusionInjection Z I (fun _ h => h)) fnB onto)
    | countable =>
      have hw := A.towerData.omega
      have ow := hw.isOrdinal (ZF.modelsKP Z)
      obtain ⟨ω₁,ho⟩ := ZF.exists_hartogsNumber Z I a.omega
      obtain ⟨_,_,un⟩ := ZF.cardinalSuccessor_existsUnique Z I ow
      have eq' := (un _ (bound.2 eq)).trans (un _ (hartogs_omega Z hw ho)).symm
      have ax : D.mem α ω₁ := eq' ▸ lt
      exact ZF.ordinal_image_bound_l I Z ow ((ho.2 α (ho.1.mem ax)).mp ax) fnB onto
  have inside : Sub D B P := fun x h => ((read x).mp h).1
  have dir : ∀ X Y, D.mem X B → D.mem Y B →
      ∃ U, D.mem U B ∧ Entry_d D U X R ∧ Entry_d D U Y R := by
    intro X Y hx hy
    obtain ⟨_,i,_,ix⟩ := (read X).mp hx
    obtain ⟨_,j,_,jy⟩ := (read Y).mp hy
    obtain ⟨k,u,ku,ux,uy⟩ := fam.2.2 i j X Y ix jy
    exact ⟨u,hit _ _ ku,ux,uy⟩
  obtain ⟨q,hq,all⟩ := side_directed_2_7 C A.towerData.omega A.above A.regular
    lower.toSidePoset small inside dir
  exact ⟨q,hq,fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hq),
    fun i x e => all x (hit i x e)⟩

/-- The forcing premise for an arbitrary fixed Π₂ matrix and one
checked parameter. It is a hypothesis, not a conclusion of maximality. -/
def MatrixDirectedBox (φ : Matrix) (κ b : D.Domain) : Prop :=
  ∀ P Q z, Cond_order_d D P Q z → DirectedClosed C P Q z κ →
    ∀ p, D.mem p P → p ≠ z →
      ∃ τ : Fin 1 → D.Domain, Check_d D p b (τ 0) ∧
        Forces_d D P Q z (piCode φ) ⟨τ,fun _ => p⟩ p

theorem directed_ub_iff :
    DirectedBox C κ b ↔ MatrixDirectedBox C ubMatrix κ b := Iff.rfl

theorem box_in_extension {φ : Matrix} {z : D.Domain}
    (ord : Cond_order_d D P R z) (gen : Generic_d D P R z K)
    (closed : DirectedClosed C P R z κ)
    (box : MatrixDirectedBox C φ κ b)
    {y : (extension_l D Z P R z K).Domain} (val : Gval_d D P R z K b y) :
    Maximality.Sat (extension_l D Z P R z K) φ y := by
  obtain ⟨p,gp⟩ := gen.inhabited
  obtain ⟨τ,chk,force⟩ := box P R z ord closed p (gen.proper _ gp).1 (gen.proper _ gp).2
  obtain ⟨e,checks,_⟩ := check_map_l ord Z gen gp
  obtain rfl := (gval_check_map_l ord Z gen gp e checks b y).mp val
  have args : ∀ i, Qval_d D P R z K (τ i) (e b) :=
    Fin.cases (checks _ _ chk) (fun i => i.elim0)
  exact (forcing_closed_truth_l Z ord gen (piCode φ) φ.code.closed
    ⟨τ,fun _ => p⟩ (env _ (e b)) args).mp ⟨p,gp,force⟩

namespace Start
variable {C : D.Models ZFC} (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "F" => extension_l D (ZFC.models_zf_l C) s.z.Q s.z.S s.z.Q s.z.H
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)

theorem positive {φ : Matrix} (A : a.RankData Ig) (bound : ClosureAt C a κ)
    (box : MatrixDirectedBox C φ κ b) {y : (F).Domain} (matchArg : s.z.f y = s.z.e b) :
    Maximality.Sat F φ y := by
  obtain ⟨t,val⟩ := gval_exists_l Zg s.z.hg b
  have eq := s.z.injF (matchArg.trans (s.z.fixesF b t val).symm)
  exact eq.symm ▸ box_in_extension C s.z.lower.order s.z.hg
    (lower_directed C A s.z.lower bound) box val

/-- A transferred failure at one particular counterexample contradicts
the conclusion of the forcing theorem in the projected extension. -/
theorem contradiction {φ : Matrix} (A : a.RankData Ig) (bound : ClosureAt C a κ)
    (box : MatrixDirectedBox C φ κ b) {u : (E).Domain} (matchArg : s.z.m u = s.z.e b)
    (failure : ∃ y x, s.z.f y = s.z.m u ∧ ∀ t, ¬ MatrixSat F φ y x t) : False := by
  obtain ⟨y,x,hy,bad⟩ := failure
  obtain ⟨t,hit⟩ := (sat_iff F φ y).mp (s.positive A bound box (hy.trans matchArg)) x
  exact bad t hit

theorem contradiction_ub (A : a.RankData Ig) (bound : ClosureAt C a κ)
    (box : DirectedBox C κ b) {u : (E).Domain} (matchArg : s.z.m u = s.z.e b)
    (failure : ∃ y x, s.z.f y = s.z.m u ∧ ∀ t, ¬ MatrixSat F ubMatrix y x t) :
    False :=
  s.contradiction A bound ((directed_ub_iff C).mp box) matchArg failure

end Start
end UltimateL.CoveringInternal
