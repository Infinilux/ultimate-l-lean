import UltimateL_WoodinGHKWPrikryODRead
import UltimateL_WoodinGHKWDegreePreservation
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! A ground cut determined by an old ordinal-definability parameter.
Its elements need not be hereditarily OD: the set I can be a degree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 260000
open LargeCardinal Pmax

set_predicate GhKWFibreCut / ghKWFibreCut_m (q I X) in M using Z.1 :=
  ⟪∀ z, z ∈ X ↔ z ⊆ I ∧ ob_sat_l(q,z)⟫

include Z in
theorem gh_kw_fibre_cut (q I : M.Domain) : ∃ X, GhKWFibreCut (M:=M) q I X := by
  obtainₛ B,pow := ⟪𝒫(I)⟫
  obtainₛ X,read := ⟪z ∈ B | ob_sat_l(q,z)⟫
  exact ⟨X,fun z => (read z).trans (and_congr_left fun _ => pow z)⟩

include Z in
theorem gh_kw_fibre_cut_od {q I X : M.Domain} (iod : Ob_d q I)
    (h : GhKWFibreCut (M:=M) q I X) : Ob_d q X := by
  let φ : UnarySchema 2 := ⟨closedₛ ghKWFibreCut_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun j => [q,I].get j,fun _ => q⟩
  apply ob_closed_l Z q φ ρ (Fin.cases (ob_parameter_l Z q) (Fin.cases iod (fun j => j.elim0)))
  intro X'
  have rd : φ.denote ρ X' ↔ GhKWFibreCut (M:=M) q I X' := by
    simp only [φ,schema_eval,ghKWFibreCut_sat_l]
    rfl
  exact rd.trans ⟨fun h' => Z.1.eq_of_same_members X' X fun z => (h' z).trans (h z).symm,
    fun e => e.symm ▸ h⟩

include Z in
theorem gh_kw_stem_bits_od {q E I H s B : M.Domain} (iod : Ob_d q I) (eod : Ob_d q E)
    (hod : Ob_d q H) (sod : Ob_d q s) (bits : GhKWStemBits (M:=M) E I H s B) : Ob_d q B := by
  let φ : UnarySchema 4 := ⟨closedₛ ghKWStemBits_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun j => [E,I,H,s].get j,fun _ => s⟩
  apply ob_closed_l Z q φ ρ (Fin.cases eod (Fin.cases iod (Fin.cases hod
    (Fin.cases sod (fun j => j.elim0)))))
  intro B'
  have rd : φ.denote ρ B' ↔ GhKWStemBits (M:=M) E I H s B' := by
    simp only [φ,schema_eval,ghKWStemBits_sat_l Z]
    rfl
  exact rd.trans ⟨fun h => Z.1.eq_of_same_members B' B fun i => (h i).trans (bits i).symm,
    fun eq => eq.symm ▸ bits⟩

set_predicate GhKWFirstBit / ghKWFirstBit_m (F X i) in M using Z.1 :=
  ⟪∃ k y, rd_entry0_sat_l(k,y,F) ∧ y ∉ X ∧ i ∈ y ∧
    ∀ j ∈ k, ∀ z, rd_entry0_sat_l(j,z,F) → z ∈ X⟫

include Z in
theorem gh_kw_first_bit_at {F X L A k y : M.Domain}
    (ol : M.IsOrdinal L) (fn : Fn0_d L A F) (ky : Rd_entry_d k y F)
    (ny : ¬ M.mem y X) (first : ∀ j, M.mem j k → ∀ z, Rd_entry_d j z F → M.mem z X)
    (i : M.Domain) : GhKWFirstBit (M:=M) F X i ↔ M.mem i y := by
  refine ⟨?_,fun iy => ⟨k,y,ky,ny,iy,first⟩⟩
  rintro ⟨j,z,jz,nz,iz,none⟩
  rcases KP.ordinal_trichotomy_l K (ol.mem (fn.bound_l ky).1) (ol.mem (fn.bound_l jz).1) with e|kj|jk
  · subst j
    exact (fn0_function_l K fn).1.2 k z y jz ky ▸ iz
  · exact (ny (none _ kj _ ky)).elim
  · exact (nz (first _ jk _ jz)).elim

#print axioms gh_kw_fibre_cut_od
#print axioms gh_kw_stem_bits_od
#print axioms gh_kw_first_bit_at
end UltimateL.Intro.RankMarker
