import UltimateL_WoodinGHCountedQuery

/-! Countable choice of reals in a full submodel of a ZFC universe
with the same reals. Pack the outer selection into one real and decode
it internally. No dependent choice assumption on the submodel is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem gh_choice_of_full_reals {V : Structure.{0}} (C : V.Models ZFC)
    (e : FullMap M V) {ω R : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) : Rcc_d J ω R := by
  let D := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have up := idx.image_l Z D e.map e.inj e.full real.1
  apply gh_restrict_real_choice Z ⟨f,(real.2 _).mpr (fn0_function_l k idx.fst)⟩
  intro P total
  have tot (i) (iw : V.mem i (e.map ω)) :
      ∃ x, V.mem x (e.map R) ∧ V.PairMember (pairs C) i x (e.map P) := by
    obtain ⟨j,jw,rfl⟩ := (e.full ω i).mp iw
    obtain ⟨x,xr,jx⟩ := total j jw
    exact ⟨e.map x,e.mem.mpr xr,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 j x P).mp jx⟩
  obtain ⟨F,fn,pass⟩ := ZFC.uniformize_l (pairs C) C tot
  obtain ⟨a,ar,read⟩ := gh_encode_packed_chart D full up fn
  obtain ⟨b,br,rfl⟩ := (e.full R a).mp ar
  obtain ⟨G,gf,rows⟩ := gh_decode_packed_chart Z real idx
    (fn0_of_function_l k ((real.2 _).mp br))
  refine ⟨G,gf,fun i x ix => ?_⟩
  obtain ⟨iw,row⟩ := (rows i x).mp ix
  let ρ : Env M 6 := ⟨fun j => [ω,f,g,b,i,x].get j,fun _ => ω⟩
  have lifted : GhPackedRow (e.map ω) (e.map f) (e.map g) (e.map b) (e.map i) (e.map x) :=
    (ghPackedRow_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5)).mp
      ((delta0_image_l e.map e.inj e.full (ghPackedRow_delta ..) ρ).mp
        ((ghPackedRow_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
          (.bound 4) (.bound 5)).mpr row))
  exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 i x P).mpr
    (pass _ _ ((read _ _).mpr ⟨e.mem.mpr iw,lifted⟩))

#print axioms gh_choice_of_full_reals
end UltimateL.Intro.RankMarker
