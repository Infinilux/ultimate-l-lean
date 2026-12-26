import UltimateL_WoodinGHWoodinBarePoint
import UltimateL_WoodinGHWoodinWideCountable

/-! Woodin (6.1)-(6.2) in the original ambient model. The ground for
the second collapse is the actual name extension HOD[p][x] from (1.3).
Both stages have literal ambient values and compatible ground maps. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

theorem gh_woodin_local_bare_two_stage {w R S p σ x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (sm : M.CardinalLessOrEqual J σ w)
    (space : Fseq_space_d J w w S) (hs : Hb_d p S) (os : Ob_d p σ)
    {B O z L C : (hb_model_l Z p).Domain}
    (row : GhWideFibre Z w S p σ B.val O.val z.val L.val C.val)
    (xs : M.mem x σ) (xr : M.mem x R) :
    let N := hb_model_l Z p
    let W := hb_model_zf_l Z p
    let I := kp_pair_l (ZF.modelsKP W)
    ∃ (κ : N.Domain) (F : M.Domain), N.IsCardinalOf I κ B ∧
      (∀ Ω, M.IsHartogsNumber J Ω w → M.mem κ.val Ω) ∧ GhWideFilter Z w S B.val L.val x F ∧
      let U := fun a : N.Domain => M.mem a.val F
      let E := extension_l N W B O z U
      Generic_d N B O z U ∧ ∃ (V : E.Models ZFC) (i : FullMap N E) (j : FullMap E M) (X G₀ : E.Domain),
        (∀ a, j.map (i.map a) = a.val) ∧ j.map X = x ∧ j.map G₀ = F ∧
        let VE := ZFC.models_zf_l V
        let JE := kp_pair_l (ZF.modelsKP VE)
        ∃ (v D Q : E.Domain) (G : M.Domain), E.IsOmega v ∧ Fseq_space_d JE v (i.map κ) D ∧
          Cond_order_d E D Q D ∧ (∀ a b, Entry_d E a b Q ↔ E.mem a D ∧ E.mem b D ∧ E.MemberSubset b a) ∧
          M.MemberSubset G (j.map D) ∧
          let H := fun b : E.Domain => M.mem (j.map b) G
          let E₂ := extension_l E VE D Q D H
          Generic_d E D Q D H ∧ E₂.Models ZFC ∧ ∃ (l : FullMap E E₂) (k : FullMap E₂ M) (T : E₂.Domain),
            k.map T = G ∧ ∀ b, k.map (l.map b) = j.map b := by
  obtain ⟨κ,card,ord,ct⟩ := gh_woodin_local_inner_cardinal_bound Z B.property
    (gh_wide_local_countable Z real ad dc sm row.1)
  obtain ⟨F,filt,g,V,i,j,X,G₀,fix,jX,jG,_⟩ :=
    gh_woodin_local_bare_extension Z real.1 space hs os row xs ((real.2 x).mp xr)
  obtain ⟨v,D,Q,G,vw,fs,order,edges,sub,gG⟩ := gh_woodin_full_collapse_generic Z V j (i.map κ)
    real ad dc (by simpa only [fix] using ct)
  let VE := ZFC.models_zf_l V
  obtain ⟨k,T,kT,fixed,_⟩ := gh_larson_fibre_extension_grounded Z VE j order sub gG
  obtain ⟨b,hb⟩ := gG.inhabited
  obtain ⟨m,checks,full,inj⟩ := check_map_l order VE gG hb
  refine ⟨κ,F,card,(fun _ one => (one.2 _ ord).mpr ct),filt,g,V,i,j,X,G₀,fix,jX,jG,
    v,D,Q,G,vw,fs,order,edges,sub,gG,preserves_zfc_l order V gG,⟨m,inj,full⟩,k,T,kT,?_⟩
  exact fun b => fixed b (m b) ((gval_check_map_l order VE gG hb m checks b (m b)).mpr rfl)

#print axioms gh_woodin_local_bare_two_stage
end UltimateL.Intro.RankMarker
