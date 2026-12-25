import UltimateL_WoodinSTHereditarySeed

/-! Exact relative constructibility for every graph between
ordinals below η. The only choice used here is the actual choice
in L[S,x]. The Σ₁ witness, both graph endpoints, and the original
seed are fixed in the ambient H(η). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "Kpi" => ZF.models_kpi_l Z

variable {w η H A B F S ξ x T y : M.Domain}
   (hw : M.IsOmega w) (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (fx : M.IsSetFunctionFromTo J x w w) (seed : Seed (M:=M) S x T)

include Z in
theorem gh_st_la0_up {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {s t x : N.Domain} (h : La0_d s t x) : La0_d (e.map s) (e.map t) (e.map x) := by
  let ρ : Env N 3 := ⟨Fin.cases t (Fin.cases x (fun _ => s)),fun _ => s⟩
  have raw := (la0_sat_l (ZF.modelsKP W) ρ (.bound 2) (.bound 0) (.bound 1)).mpr h
  exact (la0_sat_l K (image_env_l e.map ρ) (.bound 2) (.bound 0) (.bound 1)).mp
    ((delta0_image_l e.map e.inj e.full (la0_delta_l ..) ρ).mp raw)

include hw card we hh xe sub fx seed in
set_option maxHeartbeats 300000 in
theorem gh_st_relative_graph (ae : M.mem A η) (be : M.mem B η)
    (ff : M.IsSetFunctionFromTo J F A B) :
    La_d T F ↔ ∃ t, M.mem t H ∧ La0_d T t F := by
  refine ⟨?_,fun ⟨t,_,h⟩ => (la_witness_l T Z.1 F).mpr ⟨t,h⟩⟩
  intro ft
  let N := relativeModel Z T
  let W := la_model_zf_l T Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨st,xt⟩ := gh_s_seed_names Z seed
  let w₀ : N.Domain := ⟨w,la_ordinal_l T Kpi seed.transitive (hw.isOrdinal K)⟩
  let η₀ : N.Domain := ⟨η,la_ordinal_l T Kpi seed.transitive card.1⟩
  let a : N.Domain := ⟨A,la_ordinal_l T Kpi seed.transitive (card.1.mem ae)⟩
  let b : N.Domain := ⟨B,la_ordinal_l T Kpi seed.transitive (card.1.mem be)⟩
  let s : N.Domain := ⟨S,st⟩
  let z : N.Domain := ⟨x,xt⟩
  let c : N.Domain := ⟨ξ,la_ordinal_l T Kpi seed.transitive (card.1.mem xe)⟩
  let f : N.Domain := ⟨F,ft⟩
  have hw₀ : N.IsOmega w₀ := la_omega_l T Z seed.transitive hw
  have inN : N.IsCardinal I η₀ := gh_st_cardinal_back Z W e (b:=η₀) card
  have we₀ : N.mem w₀ η₀ := we
  obtain ⟨L,hL⟩ := ZF.h_exists_l I W inN
  have sh : N.MemberSubset s c := fun u us => sub u.val us
  have fn := (la_function_l T Z seed.transitive w₀ w₀ z).mpr fx
  have fg := (la_function_l T Z seed.transitive a b f).mpr ff
  obtain ⟨T₀,ts⟩ := seed_exists W s z
  have eq : T₀.val = T := (ts.image Z W (la_inner_l Z seed.transitive)).unique Z seed
  have tl := gh_st_hereditary_seed W hw₀ inN we₀ hL (ξ:=c) xe sh fn ts
  have fl := gh_st_hereditary_graph W hw₀ inN we₀ hL (A:=a) (B:=b) ae be fg
  have C := gh_larson_local_model_zfc Z hw (card.1.mem xe) sub (fn0_of_function_l K fx) seed
  have all := (gh_s_in_iff W ts).mp ((gh_larson_native_model_generates Z seed s z rfl rfl) f)
  obtain ⟨t,tl',hit⟩ := gh_st_hereditary_cover W hw₀ inN we₀ hL C tl fl all
  have tH := gh_st_hereditary_up Z W e hL (H:=H) hh (e.map t) tl'
  have read : La0_d T₀.val t.val F := gh_st_la0_up Z W e hit
  exact ⟨t.val,tH,Eq.mp (congrArg (fun u => La0_d (M:=M) u t.val F) eq) read⟩

include hw card we hh xe sub fx seed in
theorem gh_st_hereditary_real (fy : M.IsSetFunctionFromTo J y w w) :
    GhSIn S x y ↔ ∃ t, M.mem t H ∧ La0_d T t y :=
  (gh_s_in_iff Z seed).trans (gh_st_relative_graph Z hw card we hh xe sub fx seed we we fy)

#print axioms gh_st_la0_up
#print axioms gh_st_relative_graph
#print axioms gh_st_hereditary_real
end UltimateL.Intro.RankMarker
