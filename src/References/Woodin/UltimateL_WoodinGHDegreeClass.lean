import UltimateL_WoodinGHSelectedDelays
import UltimateL_WoodinGHPositiveDescent
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! An ordinal-definable space containing the original parameter.
The basis numbering comes from HOD. Only the finite words and
products are transported, never the HOD space of reals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {ω R F A α : M.Domain}

def GhODB (b : Basis M) : Prop :=
  Od_d b.w ∧ Od_d b.T ∧ Od_d b.U ∧ Od_d b.V ∧ Od_d b.E ∧ Od_d b.d

include Z in
theorem gh_od_basis (real : Baire_d J ω R) :
    ∃ b : Basis M, b.Valid Z R ∧ GhODB b := by
  let e := ghHodIncl Z
  obtain ⟨w,hw⟩ := ZF.exists_omega W
  obtain ⟨r,rr⟩ := baire_exists_l I W hw
  obtain ⟨b,h⟩ := basis_exists W rr
  have up := image_omega_kp_l e.map e.inj e.full W K h.reals.1
  have eq : ω = e.map b.w := real.1.eq_l Z.1 up
  refine ⟨b.map e.map,⟨(show Baire_d J (e.map b.w) R from eq ▸ real),image_fseq_l W Z e.map e.inj e.full h.reals.1 up h.finite,
    image_product_l e.map e.inj e.full h.two,image_product_l e.map e.inj e.full h.three,
    image_injection_l e.map e.inj e.full h.index,(image_member_l e.map e.inj e.full).mpr h.digit⟩,?_⟩
  exact ⟨hod_od_l b.w.property,hod_od_l b.T.property,hod_od_l b.U.property,
    hod_od_l b.V.property,hod_od_l b.E.property,hod_od_l b.d.property⟩

set_predicate GhDegreeSpace / ghDegreeSpace_m (ω α Y) in M using Z, Z.1, J :=
  ⟪∃ R F, baire_sat_l(ω,R) ∧ fseq_space_sat_l(ω,ω,F) ∧
    ∀ B, B ∈ Y ↔ B ⊆ R ∧ GhDegree_d(R,F,B,α)⟫

include Z in
theorem gh_degree_class (real : Baire_d J ω R) (finite : Fseq_space_d J ω ω F)
    (ord : M.IsOrdinal α) (sub : M.MemberSubset A R) (tag : GhDegree_d Z R F A α) :
    ∃ Y, Od_d Y ∧ M.mem A Y ∧
      (∀ B, M.mem B Y ↔ M.MemberSubset B R ∧ GhDegree_d Z R F B α) ∧
      ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R F B C := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ Y,s := ⟪B ∈ P | GhDegree_d(R,F,B,α)⟫ using J
  have spec B := (s B).trans (and_congr (pow B) Iff.rfl)
  refine ⟨Y,?_,(spec A).mpr ⟨sub,tag⟩,spec,fun B C hb hc =>
    gh_degree_compare Z ((spec B).mp hb).2 ((spec C).mp hc).2⟩
  let φ : UnarySchema 2 := ⟨closedₛ ghDegreeSpace_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [ω,α].get i,fun _ => ω⟩
  apply od_of_unique_l Z φ ρ (Fin.cases (real.1.isOrdinal K) (Fin.cases ord (fun i => i.elim0)))
  intro U
  have read : φ.denote ρ U ↔ GhDegreeSpace Z ω α U := by
    simp only [schema_eval,φ,ghDegreeSpace_sat_l Z]
    rfl
  refine read.trans ⟨?_,fun eq => eq.symm ▸ ⟨R,F,real,finite,spec⟩⟩
  rintro ⟨r,f,hr,hf,u⟩
  obtain rfl := baire_unique_l J Z.1 hr real
  obtain rfl : f = F := Z.1.eq_of_same_members _ _ fun a => (hf a).trans (finite a).symm
  exact Z.1.eq_of_same_members _ _ fun a => (u a).trans (spec a).symm

#print axioms gh_od_basis
#print axioms gh_degree_class
end UltimateL.Intro.RankMarker
