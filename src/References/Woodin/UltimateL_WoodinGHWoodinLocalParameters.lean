import UltimateL_WoodinGHWoodinWideAbsolute
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters

/-! The varying HOD parameters are actual pairs (p,σ) collected in ZF;
the full genuine finite-word space is hereditary OD in every parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_wide_fseq_hod {w S : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w S) (p : M.Domain) : Hb_d p S := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have v' := image_omega_kp_l e.map e.inj e.full W K vw
  have eq := v'.eq_l Z.1 hw
  obtain ⟨A,fa⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W)) W vw v
  have fa' := image_fseq_l W Z e.map e.inj e.full vw v' fa
  rw [eq] at fa'
  exact (Z.1.eq_of_same_members (e.map A) S (fun s => (fa' s).trans (space s).symm)) ▸ A.property

include Z in
theorem gh_wide_local_parameters (b D : M.Domain) :
    ∃ P F, Fn0_d D P F ∧ ∀ i p, Rd_entry_d i p F ↔ M.mem i D ∧ KPair_d M p b i := by
  have total (i : M.Domain) (_ : M.mem i D) : ∃ p, KPair_d M p b i := J.total b i
  have unique (i : M.Domain) (_ : M.mem i D) P Q (h : KPair_d M P b i) (g : KPair_d M Q b i) :
      P = Q := J.unique h g
  obtainₛ (via [unique]) P,pr := ⟪i ∈ D ↦ p | kpair0_sat_l(p,b,i)⟫ using J
  obtainₛ (point) F,fn,read := ⟪i ∈ D ↦ p ∈ P | kpair0_sat_l(p,b,i)⟫ using J
  case bound => exact fun i p ii h => (pr p).mpr ⟨i,ii,h⟩
  exact ⟨P,F,fn0_of_function_l K fn,read⟩

#print axioms gh_wide_fseq_hod
#print axioms gh_wide_local_parameters
end UltimateL.Intro.RankMarker
