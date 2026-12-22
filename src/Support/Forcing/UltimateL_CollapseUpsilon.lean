import UltimateL_SeedUpsilon
import UltimateL_LowExtension
import UltimateL_PrelimDefinable

/-! # Υ on the concrete V[K], V[H], X̄[G] of Lemma 2.17

Only the ground is required externally well founded. The common universe
is the actual forcing quotient V[K], and the local ground is its collapse
X̄. We use the projected filter to construct V[H] inside this quotient,
recover G there, and only then construct X̄[G]. No external inclusion
or equality of rank segments is an input.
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

theorem models_of_elementary {X : Structure.{u}} {Y : Structure.{v}}
    {j : X.Domain → Y.Domain} (pe : Pe_d (M := X) (N := Y) j)
    (ext : Extensional Y) {𝒯 : YesMetaZFC.SetTheory.Theory} (t : X.Models 𝒯) :
    Y.Models 𝒯 := by
  refine ⟨ext,fun φ hφ => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨a⟩ := X.nonempty
  let ρ : Env X 0 := ⟨Fin.elim0,fun _ => a⟩
  have truth := (pe φ.formula φ.freeClosed ρ).mp
    ((Structure.satisfiesSentence_iff X φ).mp (t.2 φ hφ) ρ.free)
  exact (Formula.closed_env_l _ φ.freeClosed (funext (fun k => Fin.elim0 k))).mp truth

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

include h pe graph range data

omit pe in
/-- There is no ambiguity about which preimage of the cut is compared.
This makes the projection of both successors explicit. -/
theorem CollapsedSide.double_successor (side : Side a I P R)
    (gen : Generic_d D P R P K) :
    ∃ κ : (M).Domain, (j κ).val = a.lamPlusPlus ∧
      Rd_entry_d (e a.lamPlusPlus) κ.val π := by
  obtain ⟨X,hx⟩ := gen.inhabited
  have hi := (side.carrier X).mp (gen.proper X hx).1
  have inX := (hi.successors Z data).2
  have lt := (add_omega_limit I Z data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1
  have inΘ := ZF.v_ordinal_mem_l I Z data.middleRank
    (data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _ lt)
  obtain ⟨κ,eq⟩ := (range ⟨_,inΘ⟩).mpr ⟨X,hx,inX⟩
  have cκ := (h.collapse.converse _ _).mp (graph κ)
  rw [eq] at cκ
  exact ⟨κ,congrArg Subtype.val eq,cκ⟩

/-- Claim 2.17.3 and Claim 2.17.4 after the local tower data, genericity and
one of the coding alternatives have been obtained. -/
theorem CollapsedSide.upsilon (wf : WellFounded D.mem) (side : Side a I P R)
    (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedLow a I K H) (hg : Generic_d D Q S Q H)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r) (g : Generic_d M p r p G)
    (reg : (M).IsRegularCardinal Ic δ) (strong : (M).IsStrongLimitCardinal Ic δ)
    (branches : Seed.Alternatives (j := j) (ZF.modelsKP (models_of_elementary pe
      (rt_model_ext_l Z.1 (v_transitive_l I data.middleRank) na) Zc)) c ω δ v p) :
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
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) data.towerData.omega).mp (wf.apply _)
  have carrier (x) : D.mem x Q ↔ a.LowCond I x :=
    lower.exact_iff Z (std_of_numerals Z.1 std)
  obtain ⟨f,p',L,G₀,inj,full,groundF,jp',_,pw,low,acc⟩ :=
    remark_2_16 C na h nb wf data side gen ground proj carrier lower.graph
      lower.order hg pe graph range
  have tr := v_transitive_l I data.middleRank
  have n := models_of_elementary pe (rt_model_ext_l Z.1 tr na) Zc
  have eq : p' = p := pe.injective_l Zc.1 n.1 (Subtype.ext (jp'.trans jp.symm))
  subst p'
  let X : (M).Domain := ⟨f L,(h.collapse.iso.function.bound_l pw).2⟩
  have jX : (j X).val = a.low :=
    h.inj (h.collapse.inverse_eq (graph X) ((h.collapse.converse _ _).mpr pw))
  obtain ⟨κ,top,ent⟩ := h.double_successor C nb na graph range data side gen
  have fi (x : (N).Domain) y : D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have θ (y) : D.mem y a.thetaRank ↔ ∃ t : (N).Domain, t.val = y :=
    ⟨fun a => ⟨⟨y,a⟩,rfl⟩,fun ⟨t,ht⟩ => ht ▸ t.property⟩
  have fl (x : (M).Domain) y : (W).mem y x.val ↔ ∃ t : (M).Domain, (M).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,h.collapse.transitive _ x.property _ a⟩,a,rfl⟩,
      fun ⟨_,h,eq⟩ => eq ▸ h⟩
  obtain ⟨m,mi,fm,groundM,aligned⟩ := Seed.two_windows pe n c C Subtype.val
    (fun _ _ eq => Subtype.ext eq) fi data top jX (preserves_zf_l (side.cond_order C) Z gen)
    wf θ cut tower g reg strong branches std lower hg e h.inj h.full Subtype.val
    (fun _ _ eq => Subtype.ext eq) fl f inj full (L := L) (U := G₀) rfl low acc
  exact ⟨κ,m,f,top,ent,mi,fm,groundM,inj,full,groundF,aligned⟩

end UltimateL.CoveringInternal
