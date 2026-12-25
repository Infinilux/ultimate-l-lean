import UltimateL_WoodinKWFibreIndex
import UltimateL_WoodinGHWoodinFibreChart
import UltimateL_WoodinGHWoodinLocalParameters
import UltimateL_WoodinGHWoodinWideSize

/-! For a ground-countable sample whose image is OD(p) in the actual
exterior, HOD(p) supplies a complete Boolean algebra and an internal
cardinal for it below the *old* ω₁. Every point is genuinely generic
over this very HOD.  We use the represented-trace quotient, without
asserting every OD subset is one of its traces. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 860000
open LargeCardinal Pmax

open BooleanZF

def GhKWPointAlgebra (w p T γ : M.Domain) : Prop :=
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  ∃ S, Fseq_space_d J w w S ∧
  ∃ B O z L C κ Ω : N.Domain,
    GhWideFibre Z w S p T B.val O.val z.val L.val C.val ∧ Cba_d I B O z ∧
    M.IsSetFunctionFromTo J C.val S B.val ∧
    N.IsCardinalOf I κ B ∧ Ω.val=γ ∧ N.mem κ Ω ∧
    ∀ x, M.mem x T → Generic_d N B O z (fun q => N.mem q B ∧ GhWideAt Z w S L.val q.val x)

variable {w D U S E P O I : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
local_alias "W" => preserves_zf_l f.preorder Z gen
local_alias "LJ" => kp_pair_l (ZF.modelsKP W)
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
include f cc small gen old

theorem gh_kw_point_algebra {R Ω : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w)
    (upper : Baire_d LJ (j.map w) (j.map R)) (one : M.IsHartogsNumber J Ω w)
    {p : V.Domain} (od : Ob_d p (j.map I)) :
    GhKWPointAlgebra W (j.map w) p (j.map I) (j.map Ω) := by
  obtain ⟨T,ts⟩ := ZF.fseq_space_exists_l LJ W upper.1 (j.map w)
  obtain ⟨b,o,z,l,c,chart,cba,fn,point⟩ := gh_wide_fibre_exists W upper.1 ts
    (gh_wide_fseq_hod W upper.1 ts p) od
  let H := hb_model_l W p
  let Hz := hb_model_zf_l W p
  let e := ghKWHODMap W p
  obtain ⟨κ,card⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP Hz)) (hb_model_zfc_l W p) b
  obtain ⟨h,bijection⟩ := card.2
  have inj : V.IsSetInjectionFromTo LJ h.val κ.val b.val :=
    image_injection_l e.map e.inj e.full bijection.1
  have ko : V.IsOrdinal κ.val := (KP.kp_ord_image_l (ZF.modelsKP Hz) (ZF.modelsKP W)
    e.map e.inj e.full).mp card.1.1
  obtain ⟨_,_,_,_,_,_,pow,lab,_⟩ := gh_wide_local_size_witnesses W chart.1
  obtain ⟨_,sq⟩ := ZF.exists_compositionInjection W LJ inj lab
  have lt := gh_kw_fibre_index Z f cc small gen j old real ad dc upper one ko sq
    (fun A ha => (pow A).mp ha)
  have oo : V.IsOrdinal (j.map Ω) := (KP.kp_ord_image_l K (ZF.modelsKP W) j.map j.inj j.full).mp one.1
  let bound : H.Domain := ⟨j.map Ω,ha_ordinal_l W false p oo⟩
  exact ⟨T,ts,b,o,z,l,c,κ,bound,chart,cba,fn,card,rfl,lt,point⟩

#print axioms gh_kw_point_algebra
end UltimateL.Intro.RankMarker
