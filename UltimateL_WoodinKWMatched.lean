import UltimateL_WoodinKWStarMatch
import UltimateL_WoodinKWCommon

/-!
One full collapse over a single ground. The height is an uncountable
strong limit there; it need not be regular in either model.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1450000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.ProductLevy

include small C
theorem gh_kw_height_card {v δ : N.Domain} (hw : N.IsOmega v) (height : e.map δ=Ω) :
    N.IsUncountableCardinal I v δ ∧ N.IsStrongLimitCardinal I δ := by
  have od : N.IsOrdinal δ := by
    apply (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr
    rw [height]
    exact small.one.1
  have count a (ad : N.mem a δ) : M.CardinalLessOrEqual J (e.map a) w := by
    have lt : M.mem (e.map a) Ω := height ▸ e.mem.mpr ad
    exact (small.one.2 _ (small.one.1.mem lt)).mp lt
  have impossible {a} (ac : M.CardinalLessOrEqual J (e.map a) w)
      (eq : N.Equinumerous I a δ) : False := by
    obtain ⟨h,hh⟩ := eq.symm W I
    obtain ⟨f,hf⟩ := ac
    have bad := ZF.exists_compositionInjection Z J (image_injection_l e.map e.inj e.full hh.1) hf
    rw [height] at bad
    exact KP.mem_irrefl_d K Ω ((small.one.2 _ small.one.1).mpr bad)
  have card : N.IsCardinal I δ := ⟨od,fun a ad => impossible (count a ad)⟩
  refine ⟨⟨card,?_⟩,card,?_⟩
  · apply e.mem.mp
    rw [height,(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact (small.one.2 w (small.nat.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  · intro a ad B pow
    obtain ⟨bc,bd⟩ := gh_kw_full_family Z C e small (fun b hb => (pow b).mp hb) (count a ad)
    obtain ⟨κ,kc⟩ := ZFC.cardinal_rep_l I C B
    have kd : N.mem κ δ := e.mem.mp (height.symm ▸ bd κ kc)
    obtain ⟨f,hf⟩ := kc.2.symm W I
    obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection W I (od.transitive κ kd)
    exact ⟨ZF.exists_compositionInjection W I hf.1 hg,impossible bc⟩

omit small in
def GhKWMatched (Ω R : M.Domain) : Prop :=
  ∃ v δ K₁ P S, N.IsOmega v ∧ e.map δ=Ω ∧
    N.IsUncountableCardinal I v δ ∧ N.IsStrongLimitCardinal I δ ∧ Levy W v δ K₁ P S ∧
    ∃ B O H, GhKWPrefixOrder C e Ω v B O ∧ Generic_d M B O B H ∧
    let G := GhKWUnion e H
    let V := extension_l M Z B O B H
    let E := extension_l N W P S P G
    GhKWCoherent C e v δ P S R G ∧ V.Models ZF ∧
    ∃ (u : FullMap M V) (k : FullMap E V),
      (∀ a,Gval_d M B O B H a (u.map a)) ∧
      (∀ a y,Gval_d N P S P G a y → k.map y=u.map (e.map a)) ∧
      (∃ F₀,∀ y,V.mem y (k.map F₀) ↔ ∃ q,G q ∧ u.map (e.map q)=y) ∧
      ∃ Rₑ, (∀ x,E.mem x Rₑ ↔ StandardRStar W v δ P S G x) ∧ k.map Rₑ=u.map R

theorem gh_kw_matched {R : M.Domain} (real : Baire_d J w R)
    (birth : ∀ x,M.mem x R → GhKWCollapseBirth C e Ω x)
    {δ : N.Domain} (height : e.map δ=Ω)
    (cnt : ∃ f : Nat → M.Domain,Function.Surjective f) :
    GhKWMatched Z C e Ω R := by
  obtain ⟨v,hw⟩ := ZF.exists_omega W
  obtain ⟨un,sl⟩ := gh_kw_height_card Z C e small hw height
  have od := un.1.1
  obtain ⟨K₁,P,S,high⟩ := levy_exists W v δ
  obtain ⟨B,O,frame⟩ := gh_kw_prefix_forcing Z C e hw od high height
  obtain ⟨H,gen,meet,cof,hits⟩ := gh_kw_auxiliary Z C e small real birth hw frame high height cnt
  have gg := gh_kw_union_generic C e hw frame high height od gen meet
  have coherent := gh_kw_coherent Z C e hw high height od gg cof hits
  obtain ⟨zv,u,k,checks,fix,F,F₀,eq,read⟩ := gh_kw_common Z C e frame high gen gg
  have vreal : Baire_d J (e.map v) R := by
    rw [(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact real
  refine ⟨v,δ,K₁,P,S,hw,height,un,sl,high,B,O,H,frame,gen,coherent,zv,u,k,checks,fix,
    ⟨F₀,eq.symm ▸ read⟩,?_⟩
  exact gh_kw_star_match Z C e zv u k fix hw od high vreal coherent

#print axioms gh_kw_matched
end UltimateL.Intro.RankMarker
