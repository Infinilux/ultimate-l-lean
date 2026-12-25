import UltimateL_WoodinKWTracedPoints
import UltimateL_WoodinGHWoodinBarePoint

/-! The algebra really captures the point in the extension evaluated
in the *same* exterior. The ground square commutes for all check names,
not merely some copy of HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 640000
open LargeCardinal Pmax

open BooleanZF

def GhKWSmallBirth (p γ x : M.Domain) : Prop :=
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  ∃ B O z κ Ω : N.Domain,
    Cba_d I B O z ∧ N.IsCardinalOf I κ B ∧ Ω.val = γ ∧ N.mem κ Ω ∧
    ∃ F : M.Domain, M.MemberSubset F B.val ∧
      let G := fun q : N.Domain => M.mem q.val F
      let E := extension_l N W B O z G
      Generic_d N B O z G ∧ E.Models ZFC ∧
      ∃ (k : FullMap E M) (X H : E.Domain), k.map X = x ∧ k.map H = F ∧
        (∀ a y, Gval_d N B O z G a y → k.map y = a.val) ∧
        ∀ τ y, Qval_d N B O z G τ y → GhLarsonFibreValue (ghKWHODMap Z p) B τ F (k.map y)

theorem gh_kw_small_birth {w p T γ x : M.Domain}
    (hw : M.IsOmega w) (od : Ob_d p T) (alg : GhKWPointAlgebra Z w p T γ)
    (xt : M.mem x T) (xf : M.IsSetFunctionFromTo J x w w) : GhKWSmallBirth Z p γ x := by
  obtain ⟨S,space,B,O,z,L,C,κ,Ω,chart,cba,cf,card,same,lt,_⟩ := alg
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e := ghKWHODMap Z p
  have hs := gh_wide_fseq_hod Z hw space p
  obtain ⟨F,filter,g,_⟩ := gh_woodin_local_bare_extension Z hw space hs od chart xt xf
  let G := fun q : N.Domain => M.mem q.val F
  let E := extension_l N W B O z G
  have ord := cond_order_l N W.1 (KP.exists_pair (ZF.modelsKP W)) cba.toBoolean_d
  have we := preserves_zf_l ord W g
  have sub : M.MemberSubset F (e.map B) := fun q qF => ((filter q).mp qF).1
  obtain ⟨k,H,he,fix,vals⟩ := gh_larson_fibre_extension_grounded Z W e ord sub g
  obtain ⟨a,ag⟩ := g.inhabited
  obtain ⟨i,ic,_,_⟩ := check_map_l ord W g ag
  have ground (b : N.Domain) : k.map (i b) = b.val := fix b (i b)
    ((gval_check_map_l ord W g ag i ic b (i b)).mpr rfl)
  have onto u (ou : M.IsOrdinal u) : ∃ d, k.map d=u :=
    ⟨i ⟨u,ha_ordinal_l Z false p ou⟩,ground _⟩
  obtain ⟨v,vo⟩ := ZF.exists_omega we
  have ew := (image_omega_kp_l k.map k.inj k.full we K vo).eq_l Z.1 hw
  let A : N.Domain := ⟨S,hs⟩
  have read := @gh_woodin_local_point_iff_filter M Z E we k onto v (i A) (i B) (i L) (i C)
    p T x F vo
  have sa : k.map (i A) = S := ground A
  rw [ew,sa,ground B,ground L,ground C] at read
  obtain ⟨X,xX⟩ := (read space chart.1 chart.2.1 cf chart.2.2.2.2.2 xt xf filter).mpr ⟨H,he⟩
  exact ⟨B,O,z,κ,Ω,cba,card,same,lt,F,sub,g,preserves_zfc_l ord (hb_model_zfc_l Z p) g,
    k,X,H,xX,he,fix,vals⟩

#print axioms gh_kw_small_birth
end UltimateL.Intro.RankMarker
