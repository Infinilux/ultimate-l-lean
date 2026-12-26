import UltimateL_WoodinGHSigmaRankSeed
import UltimateL_QuotientHeight
/-! Under AD the native rank map of a full-real relative seed is a real
surjection onto the *ambient* first uncountable ordinal. No wellfoundedness
or outer ZFC is needed. Bounded coding prevents a new countable enumeration
of the inner ω₁: its graph would lie in the shared product powerset. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_omega_one_norm_in_seed_internal {w R A S κ : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (t : Seed (M:=M) A R S) (hart : M.IsHartogsNumber I κ w) :
    let L := relativeModel Z S
    let J := kp_pair_l (ZF.modelsKP (la_model_zf_l S Z t.transitive))
    ∃ v α F : L.Domain, v.val=w ∧ α.val=κ ∧ Baire_d J v (t.real Z) ∧ L.IsHartogsNumber J α v ∧
      L.IsSetFunctionFromTo J F (t.real Z) α ∧ L.IsSetSurjectiveOnto J F (t.real Z) α ∧
      M.IsSetFunctionFromTo I F.val R κ ∧ M.IsSetSurjectiveOnto I F.val R κ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hr⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  have vw : e.map v = w := (image_omega_kp_l e.map e.inj e.full W K hr.1).eq_l Z.1 real.1
  obtain rfl : w = e.map v := vw.symm
  obtain ⟨α,ha⟩ := ZF.exists_hartogsNumber W J v
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W hr.1
  obtain ⟨z,hz,zv⟩ := hr.1.1.1
  obtain ⟨F,fn,onto,_⟩ := gh_countable_ordinal_norm W hr hz zv idx ha
  have fo : M.IsSetFunctionFromTo I (e.map F) R (e.map α) :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
  have hit : M.IsSetSurjectiveOnto I (e.map F) R (e.map α) := by
    intro i hi
    obtain ⟨a,aa,rfl⟩ := (e.full α i).mp hi
    obtain ⟨b,br,ba⟩ := onto a aa
    exact ⟨e.map b,e.mem.mpr br,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp ba⟩
  have ord := (KP.kp_ord_image_l k K e.map e.inj e.full).mp ha.1
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct W J α v
  obtain ⟨id,aid,_⟩ := ZF.exists_identityBijection W J α
  have succ := UltimateL.CoveringInternal.hartogs_omega W hr.1 ha
  have inf : L.IsInfiniteCardinal J v α :=
    ⟨succ.1,ZF.exists_inclusionInjection W J (ha.1.transitive.memberSubset succ.2.1)⟩
  obtain ⟨h,short⟩ := ZF.infinite_product_l J W hr.1 inf ⟨id,aid⟩ inf.2 prod
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e (w:=v) (R:=r) (F:=F) (θ:=α)
    real ad ord fo.1.2 hit short
  have outside : ¬ M.CardinalLessOrEqual I (e.map α) (e.map v) := by
    rintro ⟨G,gg⟩
    have pq : M.IsCartesianProduct I (e.map Q) (e.map α) (e.map v) :=
      image_product_l e.map e.inj e.full prod
    have small : M.MemberSubset G (e.map Q) := by
      intro b bg
      obtain ⟨i,j,ij⟩ := gg.1.1.1 b bg
      have entry : M.PairMember I i j G := ⟨b,ij,bg⟩
      exact (pq b).mpr ⟨i,gg.1.input_mem_of_pairMember entry,j,gg.1.output_mem_of_pairMember entry,ij⟩
    obtain ⟨g',_,rfl⟩ := (e.full P G).mp ((pow G).mpr small)
    let ρ := (((⟨fun _ => α,fun _ => α⟩ : Env L 1).push v).push g')
    have h₀ := (co_inj0_sat_l Z.1 (image_env_l e.map ρ) (.bound 2) (.bound 1) .newest).mpr
      ((co_inj0_iff_l K).mpr gg)
    have old := (co_inj0_sat_l W.1 ρ (.bound 2) (.bound 1) .newest).mp
      ((delta0_image_l e.map e.inj e.full (co_inj0_delta_l (.bound 2) (.bound 1) .newest) ρ).mpr h₀)
    exact KP.mem_irrefl_d k α ((ha.2 α ha.1).mpr ⟨g',(co_inj0_iff_l k).mp old⟩)
  have eq : e.map α=κ := by
    rcases KP.ordinal_trichotomy_l K ord hart.1 with e'|lt|gt
    · exact e'
    · exact (outside ((hart.2 _ ord).mp lt)).elim
    · obtain ⟨b,ba,rfl⟩ := (e.full α κ).mp gt
      obtain ⟨inj,ij⟩ := (ha.2 b (ha.1.mem ba)).mp ba
      have bi : M.IsSetInjectionFromTo I (e.map inj) (e.map b) (e.map v) :=
        image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ij
      exact (KP.mem_irrefl_d K _ ((hart.2 _ hart.1).mpr ⟨e.map inj,bi⟩)).elim
  exact ⟨v,α,F,rfl,eq,hr,ha,fn,onto,eq ▸ fo,eq ▸ hit⟩

include Z in
theorem gh_omega_one_norm_in_seed {w R A S κ : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (t : Seed (M:=M) A R S) (hart : M.IsHartogsNumber I κ w) :
    ∃ F, La_d S F ∧ M.IsSetFunctionFromTo I F R κ ∧ M.IsSetSurjectiveOnto I F R κ := by
  obtain ⟨_,_,F,_,_,_,_,_,_,fn,onto⟩ := gh_omega_one_norm_in_seed_internal Z real ad t hart
  exact ⟨F.val,F.property,fn,onto⟩

include Z in
/-- A single fixed norm, independent of x and the winning witness, works for
all the Σ²₁ real singletons whose positive witness is saturated for it. -/
theorem gh_omega_one_sigma_fibre_capture {w R Γ κ : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (top : TopGamma (M:=M) w R Γ) (hart : M.IsHartogsNumber I κ w) :
    ∃ F, M.IsSetFunctionFromTo I F R κ ∧ M.IsSetSurjectiveOnto I F R κ ∧
      ∀ {x E}, M.mem x R → ∀ {n} {u : Fin n → M.Domain}, (∀ i, M.IsOrdinal (u i)) →
      ∀ p : Rt_form_m (n+1),
      (∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x) →
      M.MemberSubset E R → Rt_truth_d E R p (Fin.cases x u) →
      (∀ b c i, Rd_entry_d b i F → Rd_entry_d c i F → (M.mem b E ↔ M.mem c E)) → RealCapture Z R Γ x := by
  obtain ⟨S,t⟩ := seed_exists Z R R
  obtain ⟨F,fr,fn,onto⟩ := gh_omega_one_norm_in_seed Z real ad t hart
  refine ⟨F,fn,onto,?_⟩
  intro x E xr n u ord p uq er pass sat
  exact gh_sigma_fibre_capture Z real ad xr t ((top R).mpr ⟨fun _ => id,real_ub Z w R⟩)
    fr hart.1 fn onto ord p uq er pass sat

#print axioms gh_omega_one_sigma_fibre_capture

#print axioms gh_omega_one_norm_in_seed
end UltimateL.Intro.RankMarker
