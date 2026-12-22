import UltimateL_InaccessibleReflection
import UltimateL_CanonicalCover

/-!
# Surjectivity in the full tower and reduction of the countable tower

This is the application in the actual collapsed side condition. The
height input in the full case is the equality from Lemma 2.14.
The countable case does not use this equality and requires its own coding.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
universe u v

variable {D : Structure.{u}} {a : Parameters D} (C : D.Models ZFC)
    {P R Q S T : D.Domain} {K H : D.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "W" => extension_l D (ZFC.models_zf_l C) P R P K
local notation "F" => extension_l D (ZFC.models_zf_l C) Q S Q H
variable {e : D.Domain → (extension_l D (ZFC.models_zf_l C) P R P K).Domain}
    {U Y B π σ d : (extension_l D (ZFC.models_zf_l C) P R P K).Domain}
    (h : CollapsedSide (N := extension_l D (ZFC.models_zf_l C) P R P K) a K e U Y B π σ d)
    (nb : Nonempty {x // (extension_l D (ZFC.models_zf_l C) P R P K).mem x B})
    (na : Nonempty {x // D.mem x a.thetaRank})
local notation "M" => rt_model_l B nb
local notation "N" => rt_model_l a.thetaRank na

variable {j : (rt_model_l B nb).Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d («M» := rt_model_l B nb) («N» := rt_model_l a.thetaRank na) j)
  (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
  (range : ∀ x, (∃ b, j b = x) ↔ unionK D K x.val)
  (c : (rt_model_l B nb).Models ZFC)
  (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  {p r v ω δ : (rt_model_l B nb).Domain}
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "G" => CollapseTrace.Induced (rt_model_l B nb) (rt_model_l a.thetaRank na) j p
local notation "E" => extension_l (rt_model_l B nb) (ZFC.models_zf_l c) p r p
  (CollapseTrace.Induced (rt_model_l B nb) (rt_model_l a.thetaRank na) j p)


theorem models_of_embedding {X : Structure.{u}} {Y : Structure.{v}}
    {j : X.Domain → Y.Domain} (pe : Pe_d («M» := X) («N» := Y) j)
    (ext : Extensional X) {𝒯 : YesMetaZFC.SetTheory.Theory} (t : Y.Models 𝒯) :
    X.Models 𝒯 := by
  refine ⟨ext,fun φ hφ => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env X 0 := ⟨Fin.elim0,f⟩
  exact (pe φ.formula φ.freeClosed ρ).mpr
    ((Formula.closed_env_l _ φ.freeClosed (funext (fun k => Fin.elim0 k))).mp
      ((Structure.satisfiesSentence_iff Y φ).mp (t.2 φ hφ) (image_env_l j ρ).free))

include data

/-- Choosing an inaccessible Θ suffices to obtain the full local ZFC
models used by the forcing library. Mere regularity is not asserted to do so. -/
theorem middle_zfc (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta) : (N).Models ZFC := by
  have dt := data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _ (data.delta_low Z)
  have wt := data.thetaRegular.isCardinal.1.transitive _ dt _ data.above
  obtain ⟨_,_,sm,th⟩ := zc_inaccessible_l C data.towerData.omega wt
    strongTheta.1 strongTheta.2 data.middleRank
  exact th.membership_l I Z data.towerData.omega sm na

include h pe in
theorem CollapsedSide.local_zfc (side : Side a I P R)
    (gen : Generic_d D P R P K) (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta) :
    (M).Models ZFC :=
  models_of_embedding pe
    (rt_model_ext_l (preserves_zf_l (side.cond_order C) Z gen).1 h.collapse.transitive nb)
    (middle_zfc C na data strongTheta)

include pe in
theorem local_limit (cut : (j δ).val = a.delta)
    (strong : D.IsStrongLimitCardinal I a.delta) :
    (M).IsRegularCardinal Ic δ ∧ (M).IsStrongLimitCardinal Ic δ := by
  have tr := v_transitive_l I data.middleRank
  have n := models_of_elementary pe (rt_model_ext_l Z.1 tr na) c
  have fi (x : (N).Domain) y : D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  exact Seed.local_inaccessible n Z Subtype.val (fun _ _ eq => Subtype.ext eq)
    fi Zc pe δ (cut.symm ▸ data.regular) (cut.symm ▸ strong)

omit data

include h pe graph range

theorem CollapsedSide.alternatives (wf : WellFounded D.mem) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) (gen : Generic_d D P R P K)
    (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r)
    (full : a.kind = .full → d = e a.delta)
    (count : a.kind = .countable → ∀ x, Seed.Coded M N j δ x) :
    Seed.Alternatives (j := j) (ZF.modelsKP (models_of_elementary pe
      (rt_model_ext_l Z.1 (v_transitive_l I A.middleRank) na) Zc)) c ω δ v p := by
  have carrier := tower.carrier
  cases eq : a.kind with
  | countable =>
    rw [eq] at carrier
    exact .inr ⟨carrier,count eq⟩
  | full =>
    rw [eq] at carrier
    refine .inl ⟨carrier,?_,?_⟩
    all_goals
      have tr := v_transitive_l I A.middleRank
      have fi (x : (N).Domain) y :
          D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
        ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
    · have fl (x : (M).Domain) y :
          (W).mem y x.val ↔ ∃ t : (M).Domain, (M).mem t x ∧ t.val = y :=
        ⟨fun a => ⟨⟨y,h.collapse.transitive _ x.property _ a⟩,a,rfl⟩,
          fun ⟨_,h,eq⟩ => eq ▸ h⟩
      have de := (h.collapse.converse _ _).mp (graph δ)
      rw [cut] at de
      have bd := h.collapse.iso.function.bound_l h.height
      have deq := h.collapse.iso.function.2.2 _ bd.1 _ δ.property _ bd.2 de h.height
      exact Seed.same_height_of_eq Subtype.val (fun x : (N).Domain => e x.val)
        (fun _ _ he => Subtype.ext he) (fun _ _ he => Subtype.ext (h.inj he)) fl
        (image_full_comp_l («M» := N) («N» := D) («F» := W) Subtype.val e fi h.full)
        (deq.trans ((full eq).trans (congrArg e cut).symm))
    · have std := (std_omega_acc_iff_l (ZF.modelsKP Z) A.towerData.omega).mp (wf.apply _)
      obtain ⟨_,_,_,sk,codes⟩ := canonical_graphs C std A
      have θ (y) : D.mem y a.thetaRank ↔ ∃ t : (N).Domain, t.val = y :=
        ⟨fun a => ⟨⟨y,a⟩,rfl⟩,fun ⟨t,ht⟩ => ht ▸ t.property⟩
      have win : Seed.GroundWindow D N M Subtype.val j a δ K :=
        ⟨fun _ _ he => Subtype.ext he,fi,θ,cut,range⟩
      exact Seed.small_cover C _ win A strong sk codes side gen

/-- Equality Υ for either tower. The only coding input left is specific
to the countable tower and can be discarded entirely for the full tower. -/
theorem CollapsedSide.upsilon_native (wf : WellFounded D.mem) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedLow a I K H) (hg : Generic_d D Q S Q H)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r) (g : Generic_d M p r p G)
    (full : a.kind = .full → d = e a.delta)
    (count : a.kind = .countable → ∀ x, Seed.Coded M N j δ x) :
    ∃ (κ : (M).Domain) (m : (E).Domain → (W).Domain) (f : (F).Domain → (W).Domain),
      (j κ).val = a.lamPlusPlus ∧ Rd_entry_d (e a.lamPlusPlus) κ.val π ∧
      Function.Injective m ∧
      (∀ x y, (W).mem y (m x) ↔ ∃ b, (E).mem b x ∧ m b = y) ∧
      (∀ x y, Gval_d M p r p G x y → m y = x.val) ∧
      Function.Injective f ∧
      (∀ x y, (W).mem y (f x) ↔ ∃ b, (F).mem b x ∧ f b = y) ∧
      (∀ x y, Gval_d D Q S Q H x y → f y = e x) ∧
      Seed.Aligned (preserves_zf_l tower.order Zc g) (preserves_zf_l lower.order Z hg)
        m f κ.val := by
  obtain ⟨reg,lim⟩ := local_limit C nb na pe c A.toRankData cut strong
  have alt := h.alternatives C nb na pe graph range c wf A strong side gen cut tower full count
  exact h.upsilon C nb na pe graph range c A.toRankData wf side gen ground lower proj hg jp cut
    tower g reg lim alt

/-- Full tower case: no countable coding, no function-selector hypothesis. -/
theorem CollapsedSide.upsilon_full (wf : WellFounded D.mem) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedLow a I K H) (hg : Generic_d D Q S Q H)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r) (g : Generic_d M p r p G)
    (kind : a.kind = .full) (height : d = e a.delta) :
    ∃ (κ : (M).Domain) (m : (E).Domain → (W).Domain) (f : (F).Domain → (W).Domain),
      (j κ).val = a.lamPlusPlus ∧ Rd_entry_d (e a.lamPlusPlus) κ.val π ∧
      Function.Injective m ∧
      (∀ x y, (W).mem y (m x) ↔ ∃ b, (E).mem b x ∧ m b = y) ∧
      (∀ x y, Gval_d M p r p G x y → m y = x.val) ∧
      Function.Injective f ∧
      (∀ x y, (W).mem y (f x) ↔ ∃ b, (F).mem b x ∧ f b = y) ∧
      (∀ x y, Gval_d D Q S Q H x y → f y = e x) ∧
      Seed.Aligned (preserves_zf_l tower.order Zc g) (preserves_zf_l lower.order Z hg)
        m f κ.val := by
  apply h.upsilon_native C nb na pe graph range c wf A strong side gen ground lower proj hg
    jp cut tower g (fun _ => height)
  intro bad
  cases kind.symm.trans bad

end UltimateL.CoveringInternal
