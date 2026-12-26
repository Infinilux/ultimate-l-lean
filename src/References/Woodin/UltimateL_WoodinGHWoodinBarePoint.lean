import UltimateL_WoodinGHWoodinFibreChart
import UltimateL_WoodinGHWoodinWideRecovery
import UltimateL_WoodinGHLarsonFirstExtensionFactor
import UltimateL_WoodinGHLarsonFibreAtomic

/-! Woodin 1.63 (1.3) with the forcing meaning of extension. The
actual name-valued ZFC extension of HOD[p] by the point filter is the
least full ZF intermediate class containing the ground and x. This is
not an identification with a recomputed HOD of an ordered pair. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

theorem gh_woodin_local_bare_extension {w S p σ x : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w S) (hs : Hb_d p S) (os : Ob_d p σ)
    {B O z L C : (hb_model_l Z p).Domain}
    (row : GhWideFibre Z w S p σ B.val O.val z.val L.val C.val)
    (xs : M.mem x σ) (xf : M.IsSetFunctionFromTo J x w w) :
    let N := hb_model_l Z p
    let W := hb_model_zf_l Z p
    ∃ F : M.Domain, GhWideFilter Z w S B.val L.val x F ∧
      let U := fun a : N.Domain => M.mem a.val F
      let E := extension_l N W B O z U
      Generic_d N B O z U ∧ E.Models ZFC ∧
        ∃ (i : FullMap N E) (j : FullMap E M) (X G : E.Domain),
          (∀ a, j.map (i.map a) = a.val) ∧ j.map X = x ∧ j.map G = F ∧
          ∀ (P : Structure.{0}) (_ : P.Models ZF) (k : FullMap P M),
            (∀ a : N.Domain, ∃ b, k.map b = a.val) → (∃ b, k.map b = x) →
            ∃ f : FullMap E P, ∀ y, k.map (f.map y) = j.map y := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨ba,cf,generic⟩ := gh_wide_fibre_sound Z hw space hs os row
  obtain ⟨F,filter⟩ := gh_woodin_local_point_filter Z w S B.val L.val x
  let U := fun a : N.Domain => M.mem a.val F
  have eq : U = (fun a : N.Domain => N.mem a B ∧ GhWideAt Z w S L.val a.val x) :=
    funext fun a => propext (filter a.val)
  have g : Generic_d N B O z U := eq ▸ generic x xs
  let E := extension_l N W B O z U
  have ord := cond_order_l N W.1 (KP.exists_pair (ZF.modelsKP W)) ba.toBoolean_d
  have we := preserves_zf_l ord W g
  have sub : M.MemberSubset F (e.map B) := fun q qF => ((filter q).mp qF).1
  obtain ⟨j,G,jG,fix,read⟩ := gh_larson_fibre_extension_grounded Z W e ord sub g
  obtain ⟨a,af⟩ := g.inhabited
  obtain ⟨im,ic,jfull,ii⟩ := check_map_l ord W g af
  let i : FullMap N E := ⟨im,ii,jfull⟩
  have agree b := fix b (i.map b) ((gval_check_map_l ord W g af im ic b (im b)).mpr rfl)
  have both (P : Structure.{0}) (V : P.Models ZF) (k : FullMap P M)
      (ground : ∀ a : N.Domain, ∃ b, k.map b = a.val) :
      (∃ b, k.map b = x) ↔ ∃ b, k.map b = F := by
    have onto o (og : M.IsOrdinal o) := ground (⟨o,ha_ordinal_l Z false p og⟩ : N.Domain)
    obtain ⟨v,vw⟩ := ZF.exists_omega V
    have ew := (image_omega_kp_l k.map k.inj k.full V K vw).eq_l Z.1 hw
    obtain ⟨A,eA⟩ := ground (⟨S,hs⟩ : N.Domain)
    obtain ⟨b,eb⟩ := ground B
    obtain ⟨l,el⟩ := ground L
    obtain ⟨c,ec⟩ := ground C
    have recov := @gh_woodin_local_point_iff_filter M Z P V k onto v A b l c p σ x F vw
    rw [ew,eA,eb,el,ec] at recov
    exact recov space row.1 row.2.1 cf row.2.2.2.2.2 xs xf filter
  obtain ⟨X,xX⟩ := (both E we j (fun b => ⟨i.map b,agree b⟩)).mpr ⟨G,jG⟩
  refine ⟨F,filter,g,preserves_zfc_l ord (hb_model_zfc_l Z p) g,i,j,X,G,agree,xX,jG,?_⟩
  intro P V k ground xk
  obtain ⟨f,match'⟩ := gh_larson_full_factor e k ground
  exact gh_larson_factor_realized_extension Z W V e k f match' j read ((both P V k ground).mp xk)

#print axioms gh_woodin_local_bare_extension
end UltimateL.Intro.RankMarker
