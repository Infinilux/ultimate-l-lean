import UltimateL_WoodinSteelSharpRankLabels
import UltimateL_WoodinGHScottFixed
/-! Steel DMT 6.4, footnote 15: a kappa-complete outer ultrafilter is constant
on one real section of any correctly ranked inner ordinal sequence. The
measure itself need not belong to the inner model. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
set_option maxHeartbeats 3000000 in
theorem relative_ranked_constant {w R θ κ Q G F : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ok : N.IsOrdinal κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (fn : N.IsSetFunctionFromTo J F κ Q)
    (tk : N.mem θ κ) (ultra : Maximal_d (ℳ := M) (e.map κ) U)
    (cc : Ed_complete_d (M:=M) (e.map κ) (e.map κ) U) :
    ∃ A E, N.mem A Q ∧ M.mem E U ∧ ∀ i, M.mem (e.map i) E → Rd_entry_d i A F := by
  have oK := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp ok
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have fiber {f : N.Domain} (ft : N.IsSetFunctionFromTo J f κ θ) :
      ∃ x E, N.mem x θ ∧ M.mem E U ∧ ∀ i, M.mem (e.map i) E → Rd_entry_d i x f := by
    have gt := KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full ft
    let q : Nu_rep_m I (e.map κ) := ⟨e.map f,gt.1,gt.2.1⟩
    obtain ⟨c,ct,E,eu,ce⟩ := gh_small_fiber Z ultra oK cc (e.map θ) (e.mem.mpr tk) q (e.map κ)
      ultra.1.2.1 (fun i ik => gt.2.2 i ik)
    obtain ⟨x,xt,rfl⟩ := (e.full _ _).mp ct
    exact ⟨x,E,xt,eu,fun i hi => (ent i x f).mpr (ce (e.map i) hi)⟩
  obtain ⟨F₀,f₀,comp⟩ := ZF.exists_compositionFunction W J fn (fn0_function_l K₀ rw.2.2.1)
  obtain ⟨ξ,E,xt,eu,first⟩ := fiber f₀
  obtain ⟨g,gf,same⟩ := ranked_slice_labels W real th ok rw fn xt
  obtain ⟨b,E',_,eu',second⟩ := fiber gf
  obtain ⟨D,du,de,de'⟩ := ultra.1.2.2.2 E E' eu eu'
  obtain ⟨a,ad⟩ := ultra.2.1 D du
  obtain ⟨i₀,_,rfl⟩ := (e.full κ a).mp (ultra.1.1 D du a ad)
  obtain ⟨_,A,ia,ax⟩ := (comp _ _).mp (first i₀ (de _ ad))
  refine ⟨A,D,fn.output_mem_of_pairMember ia,du,?_⟩
  intro i di
  obtain ⟨_,B,ib,bx⟩ := (comp _ _).mp (first i (de _ di))
  obtain rfl := same ia ib ax bx (second i₀ (de' _ ad)) (second i (de' _ di))
  exact ib

include Z in
set_option maxHeartbeats 3000000 in
theorem real_complete_over_ranked_model {w R θ κ Q G F P : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ok : N.IsOrdinal κ)
    (rw : RankedWadge (D:=N) w R Q θ G)
    (fn : N.IsSetFunctionFromTo J F R P) (tk : N.mem θ κ)
    (ultra : Maximal_d (ℳ := M) (e.map κ) U) (cc : Ed_complete_d (M:=M) (e.map κ) (e.map κ) U)
    (large : ∀ x, N.mem x R → ∀ A, Rd_entry_d x A F → M.mem (e.map A) U) :
    ∃ I₀, M.mem I₀ U ∧ ∀ a, M.mem a I₀ ↔ M.mem a (e.map κ) ∧
      ∀ x, M.mem x (e.map R) → ∀ T, Rd_entry_d x T (e.map F) → M.mem a T := by
  obtainₛ (point) H,hf,read := ⟪i ∈ κ ↦ B ∈ Q | ∀ x, x ∈ B ↔ x ∈ R ∧ ∃ T, rd_entry0_sat_l(x,T,F) ∧ i ∈ T⟫ using J
  case value =>
    intro i _
    obtainₛ B,law := ⟪x ∈ R | ∃ T, rd_entry0_sat_l(x,T,F) ∧ i ∈ T⟫
    exact ⟨B,(rw.1 B).mpr (fun x h => ((law x).mp h).1),law,fun A h => W.1.eq_of_same_members B A (fun x => (law x).trans (h x).symm)⟩
  obtain ⟨A,E,_,eu,hit⟩ := relative_ranked_constant W Z e real th ok rw hf tk ultra cc
  have efn := KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full fn
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have inside x (xr : N.mem x R) : N.mem x A := by
    obtain ⟨T,_,xt⟩ := fn.2.2 x xr
    obtain ⟨D,du,de,dt⟩ := ultra.1.2.2.2 E (e.map T) eu (large x xr T xt)
    obtain ⟨a,ad⟩ := ultra.2.1 D du
    obtain ⟨i,_,rfl⟩ := (e.full κ a).mp (ultra.1.1 D du a ad)
    exact (((read i A).mp (hit i (de _ ad))).2 x).mpr ⟨xr,T,xt,e.mem.mp (dt _ ad)⟩
  let R' := e.map R
  let F' := e.map F
  let κ' := e.map κ
  obtainₛ I₀,law := ⟪a ∈ κ' | ∀ x ∈ R', ∀ T, rd_entry0_sat_l(x,T,F') → a ∈ T⟫
  refine ⟨I₀,ultra.1.2.2.1 E I₀ eu ?_ (fun a ha => ((law a).mp ha).1),law⟩
  intro a ae
  have ak := ultra.1.1 E eu a ae
  obtain ⟨i,ik,rfl⟩ := (e.full κ a).mp ak
  apply (law _).mpr
  refine ⟨ak,?_⟩
  intro x xr T xt
  obtain ⟨x₀,xr₀,rfl⟩ := (e.full R x).mp xr
  obtain ⟨T₀,tt,xt₀⟩ := fn.2.2 x₀ xr₀
  obtain rfl := efn.1.2 _ _ _ ((ent x₀ T₀ F).mp xt₀) xt
  obtain ⟨_,T',xt',it⟩ := (((read i A).mp (hit i ae)).2 x₀).mp (inside x₀ xr₀)
  obtain rfl := fn.1.2 _ _ _ xt₀ xt'
  exact e.mem.mpr it

include Z in

/- The rank function itself need not be supplied: internal signed Wadge
semilinearity and Martin--Monk well-foundedness produce it of the correct
length. These are pointclass facts, not completeness assumptions on U. -/
set_option maxHeartbeats 3000000 in
theorem real_complete_over_wadge_model {w R θ κ F P : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ok : N.IsOrdinal κ)
    (ad : AD_d J) (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (fn : N.IsSetFunctionFromTo J F R P) (tk : N.mem θ κ)
    (ultra : Maximal_d (ℳ := M) (e.map κ) U) (cc : Ed_complete_d (M:=M) (e.map κ) (e.map κ) U)
    (large : ∀ x, N.mem x R → ∀ A, Rd_entry_d x A F → M.mem (e.map A) U) :
    ∃ I₀, M.mem I₀ U ∧ ∀ a, M.mem a I₀ ↔ M.mem a (e.map κ) ∧
      ∀ x, M.mem x (e.map R) → ∀ T, Rd_entry_d x T (e.map F) → M.mem a T := by
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet W R
  have semi := unary_wadge_semilinearity_of_ad W real ad
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima W real semi pow (minimum Q pow)
  obtain rfl := gh_union_ranked_theta W real th rw semi
  exact real_complete_over_ranked_model W Z e real th ok rw fn tk ultra cc large

#print axioms real_complete_over_wadge_model

#print axioms relative_ranked_constant
#print axioms real_complete_over_ranked_model
end UltimateL.Intro.RankMarker.SteelCaseTwo
