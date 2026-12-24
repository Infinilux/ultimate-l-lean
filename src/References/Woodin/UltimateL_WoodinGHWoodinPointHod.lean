import UltimateL_WoodinGHWoodinWideRecovery

/-! Equality, object by object, of the two actual relative HODs for
(p,x) and (p,G_x). In particular this does not assume either equality
of extensions or OD interdefinability of the parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

include Z in
private theorem hb_change {P p y : M.Domain} (base : Ob_d P p) (hy : Hb_d p y) : Hb_d P y := by
  obtain ⟨T,tt,yt,all⟩ := hy
  exact ⟨T,tt,yt,fun a at' => oa_bracket_l.mpr (ob_trans_l Z base (oa_bracket_l.mp (all a at')))⟩

/-- The real and its Boolean ultrafilter give literally the same relative
HOD. The two packed parameters are ordered pairs in the original model. -/
theorem gh_woodin_local_same_hod {w S p σ B L C x F px pF : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w S)
    (hs : Hb_d p S) (hb : Hb_d p B) (hl : Hb_d p L) (hc : Hb_d p C)
    (labels : GhWideTraceLabels Z w S p σ B) (reps : GhWideTraceReps Z p B L)
    (fn : M.IsSetFunctionFromTo J C S B) (cyl : GhWideCylinderTable Z w S σ B L C)
    (xs : M.mem x σ) (xf : M.IsSetFunctionFromTo J x w w) (filter : GhWideFilter Z w S B L x F)
    (pairX : KPair_d M px p x) (pairG : KPair_d M pF p F) :
    ∀ y, Hb_d px y ↔ Hb_d pF y := by
  have agree P (pP : Ob_d P p) : Hb_d P x ↔ Hb_d P F := by
    let N := hb_model_l Z P
    let W := hb_model_zf_l Z P
    let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
      fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
    let A : N.Domain := ⟨S,hb_change Z pP hs⟩
    let b : N.Domain := ⟨B,hb_change Z pP hb⟩
    let l : N.Domain := ⟨L,hb_change Z pP hl⟩
    let c : N.Domain := ⟨C,hb_change Z pP hc⟩
    obtain ⟨v,vw⟩ := ZF.exists_omega W
    have top := image_omega_kp_l e.map e.inj e.full W K vw
    have eq := top.eq_l Z.1 hw
    have range (y : M.Domain) : (∃ a : N.Domain, e.map a=y) ↔ Hb_d P y :=
      ⟨fun ⟨a,eq⟩ => eq ▸ a.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
    have onto o (ord : M.IsOrdinal o) : ∃ a, e.map a = o := ⟨⟨o,ha_ordinal_l Z false P ord⟩,rfl⟩
    have both := gh_woodin_local_point_iff_filter Z W e onto (A:=A) (B:=b) (L:=l) (C:=c)
      vw (eq.symm ▸ space) (eq.symm ▸ labels) reps fn (eq.symm ▸ cyl)
      xs (eq.symm ▸ xf) (eq.symm ▸ filter)
    exact (range x).symm.trans (both.trans (range F))
  have ox := ob_pair_components_l Z px (ob_parameter_l Z px) pairX
  have og := ob_pair_components_l Z pF (ob_parameter_l Z pF) pairG
  have hx : Hb_d px x := by
    apply ha_of_members_l Z (oa_bracket_l.mpr ox.2)
    intro t tx
    obtain ⟨a,b,kp⟩ := xf.1.1 t tx
    have edge : Rd_entry_d a b x := ⟨t,kp,tx⟩
    exact ha_kpair_l Z (ha_ordinal_l Z false px ((hw.isOrdinal K).mem (xf.input_mem_of_pairMember edge)))
      (ha_ordinal_l Z false px ((hw.isOrdinal K).mem (xf.output_mem_of_pairMember edge))) kp
  have hF : Hb_d pF F := ha_of_members_l Z (oa_bracket_l.mpr og.2) (fun a af =>
    hb_change Z og.1 (ha_trans_l hb ((filter a).mp af).1))
  have u := ob_pair_l Z px ox.1 (oa_bracket_l.mp (ha_oa_l ((agree px ox.1).mp hx))) pairG
  have v := ob_pair_l Z pF og.1 (oa_bracket_l.mp (ha_oa_l ((agree pF og.1).mpr hF))) pairX
  exact fun _ => ⟨hb_change Z v,hb_change Z u⟩

#print axioms gh_woodin_local_same_hod
end UltimateL.Intro.RankMarker
