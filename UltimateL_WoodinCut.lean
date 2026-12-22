import UltimateL_WoodinUniform
import UltimateL_CommonOuter
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness

/-! A partial positive capture theorem and restrictions on a possible
counterexample. All the notions of constructibility below are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u

section Constructible
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Every constructible set already belongs to each relative HOD. -/
theorem constructible_in_hod {x S : M.Domain} (tr : M.TransitiveSet S)
    (hx : L_d (M := M) x) : ∃ z : (relativeHOD Z tr).Domain, z.val.val = x := by
  let inner := relativeHOD_inner Z tr
  let K := ZFC.models_zf_l (relativeHOD_zfc Z tr)
  obtain ⟨α,X,⟨o,v⟩,mem⟩ := hx
  obtain ⟨β,eq⟩ := inner.ord α o
  obtain ⟨Y,vy⟩ := jh_value_exists_l (ZF.models_kpi_l K) β
  have im := vy.image_l (M := relativeHOD Z tr) (N := M) (fun t => t.val.val) inner.inj inner.full
  rw [eq] at im
  have same : Y.val.val = X := jh_value_unique_l (ZF.models_kpi_l Z) im v
  obtain ⟨z,_,hz⟩ := (inner.full Y x).mp (same.symm ▸ mem)
  exact ⟨z,hz⟩

/-- In particular the single UB parameter R suffices simultaneously
for all constructible reals, even without the Ultimate-L scheme. -/
theorem capture_constructible {w R Γ x : M.Domain}
    (good : TopGamma (M := M) w R Γ) (hx : L_d (M := M) x) : RealCapture Z R Γ x := by
  obtain ⟨S,s⟩ := seed_exists Z R R
  exact ⟨R,S,(good R).mpr ⟨fun _ h => h,real_ub Z w R⟩,s,constructible_in_hod Z s.transitive hx⟩

/-- A counterexample would have to evade every bounded code, for
every UB parameter of its own model. -/
theorem no_code_of_miss {R Γ x : M.Domain} (miss : ¬ ODCapture Z R Γ x)
    {B T : M.Domain} (hb : M.mem B Γ) (t : Seed (M := M) B R T)
    (y : (relativeModel Z T).Domain) (eq : y.val = x) :
    ¬ BoundedCode (la_model_zf_l T Z t.transitive) y :=
  fun code => miss ⟨B,T,hb,t,y,eq,(od_iff_boundedCode _).mpr code⟩
end Constructible

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {R A S : V.Domain} (s : Seed (M := V) A R S)
local_alias "Y" => ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
variable (d : RankCut Y)
local_alias "K" => d.model Y
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "L" => relativeModel Z S

/-- Fix the rank bound from the outer seed before picking the missed
real. The same x is nonconstructible in the cut, yet has a code below
that fixed ordinal in the outer Jensen model. -/
theorem gap_witness (k : K.Models ZFC) (gap : Gap C s d k) :
    ∃ α X, V_d (kp_pair_l (ZF.modelsKP W)) α X ∧ L.IsLimitOrdinal α ∧
      L.mem (s.real Z) X ∧ Lr_reflect_d (M := L) decode X ∧
      ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := K) v r g ∧
        ∃ x, K.mem x r ∧ ¬ L_d (M := K) x ∧
          (∃ q, L.mem q α ∧ Od_eval_d (kp_pair_l (ZF.modelsKP W)) q x.val.val) ∧
          ∀ B T, K.mem B g → ∀ t : Seed (M := K) B r T,
            ∀ y : (relativeModel (ZFC.models_zf_l k) T).Domain, y.val = x →
              ¬ BoundedCode (la_model_zf_l T (ZFC.models_zf_l k) t.transitive) y := by
  obtain ⟨α,X,rank,lim,re,reflect,codes⟩ := uniform_rank W (s.real Z)
  obtain ⟨v,r,g,hr,hg,x,hx,real,od,no⟩ := gap
  refine ⟨α,X,rank,lim,re,reflect,v,r,g,hr,hg,x,hx,?_,(codes _ real).mp od,?_⟩
  · intro h
    exact no ((capture_iff_od _ hr hx).mp (capture_constructible _ hg h))
  · intro B T hb t y eq
    exact no_code_of_miss _ no hb t y eq

#print axioms capture_constructible
#print axioms gap_witness
end UltimateL.Intro.RankMarker
