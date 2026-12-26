import UltimateL_WoodinGHWoodinMarkedCollapseFormula
import UltimateL_WoodinGHWoodinMarkedTruth
import UltimateL_WoodinGHWoodinBareProjection

/-! Interpret the transferred formula with the actual point and actual
checked parameters. The two generics must not be identified. The first
is recovered with the genuine cylinder table; the collapse generic over
that very first model is supplied separately by the bare projection
theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l V
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

theorem gh_woodin_marked_projection_of_row (e : FullMap N M)
    {B O z w S C c f g d : N.Domain} {R G x : M.Domain}
    (real : Baire_d J (e.map w) R) (ad : AD_d J) (dc : Dc_d J (e.map w))
    (cap : M.CardinalLessOrEqual J (e.map d) (e.map w))
    (ord : Cond_order_d N B O z) (sub : M.MemberSubset G (e.map B))
    (gen : Generic_d N B O z (fun b => M.mem (e.map b) G))
    (decode : GhPrefixDecode (e.map S) (e.map C) G x)
    (test : MarkedTruth W B O z (fun b => M.mem (e.map b) G)
      (ghWoodinMarkedCollapseFormula ghWoodinProjectionFormula) (fun j => [w,S,C,c,f,g,d].get j)) :
    GhWideProjection Z (e.map w) R (e.map S) (e.map c) (e.map f) (e.map g) x := by
  let U₀ := fun b => M.mem (e.map b) G
  let E := extension_l N W B O z U₀
  let W' := preserves_zf_l ord W gen
  obtain ⟨j,_,_,fixed,_⟩ := gh_larson_fibre_extension_grounded Z W e ord sub gen
  obtain ⟨i,Y,old,accepted,yes⟩ := test
  have agree a := fixed a (i a) (old a)
  have jG : j.map Y=G := by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro ag
      obtain ⟨b,bY,rfl⟩ := (j.full Y a).mp ag
      obtain ⟨a,aG,rfl⟩ := (accepted b).mp bY
      exact (agree a).symm ▸ aG
    · intro ag
      obtain ⟨b,_,rfl⟩ := (e.full B a).mp (sub a ag)
      exact (j.full Y (e.map b)).mpr ⟨i b,(accepted _).mpr ⟨b,ag,rfl⟩,agree b⟩
  let ρ : Env E 8 := ⟨Fin.cases Y (fun j => i ([w,S,C,c,f,g,d].get j)),fun _ => i B⟩
  obtain ⟨X,decoded,force⟩ := (gh_woodin_marked_collapse_read W' ghWoodinProjectionFormula
    gh_woodin_projection_formula_closed ρ).mp yes
  have jX : j.map X=x := by
    apply gh_prefix_decode_unique Z _ decode
    have dx : GhPrefixDecode (i S) (i C) Y X := decoded
    simpa only [agree,jG] using gh_prefix_decode_image Z W' j dx
  obtain ⟨v,vw⟩ := ZF.exists_omega W'
  have eq := (image_omega_kp_l j.map j.inj j.full W' K vw).eq_l Z.1 real.1
  have iw : E.IsOmega (i w) := (j.inj (eq.trans (agree w).symm)) ▸ vw
  have force' (D Q : E.Domain) (cand : GhNativeCollapseOrder W' (i w) (i d) D Q) :
      ∀ q, E.mem q D → q≠D → Check_forces_at_d D Q D q ghWoodinProjectionFormula
        (fun t => [i w,i S,i c,i f,i g,X].get t) := force D Q cand
  have hit := gh_woodin_projection_of_bare_forcing Z (preserves_zfc_l ord V gen) j iw
    (by rw [agree w]; exact real) ad (by rw [agree w]; exact dc) (by rw [agree d,agree w]; exact cap)
    (f:=i f) (g:=i g) (fun D Q fs _ edges => force' D Q ⟨fs,edges⟩)
  simpa only [agree,jX] using hit

#print axioms gh_woodin_marked_projection_of_row
end UltimateL.Intro.RankMarker
