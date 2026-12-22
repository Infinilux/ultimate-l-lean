import UltimateL_GraphUpsilon
import UltimateL_LowNamed
import UltimateL_BranchUpsilon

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

include h pe graph range data

variable {W₀ : D.Domain}
omit pe in
/-- There is no ambiguity about which preimage of the cut is compared.
This makes the projection of both successors explicit. -/
theorem CollapsedSide.named_double_successor (up : a.Upper I W₀ P R)
    (gen : Generic_d D P R P K) :
    ∃ κ : (M).Domain, (j κ).val = a.lamPlusPlus ∧
      Rd_entry_d (e a.lamPlusPlus) κ.val π := by
  obtain ⟨X,hx⟩ := gen.inhabited
  have hi : a.HighCond I X := up.sound Z (gen.proper X hx).1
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
theorem CollapsedSide.graph_upsilon (up : a.Upper I W₀ P R)
    (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedOn a I K H Q) (hg : Generic_d D Q S Q H)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r) (g : Generic_d M p r p G)
    (reg : (M).IsRegularCardinal Ic δ) (strong : (M).IsStrongLimitCardinal Ic δ)
    (branches : Seed.GraphAlternatives (j := j) (ZF.modelsKP (models_of_elementary pe
      (rt_model_ext_l Z.1 (v_transitive_l I data.middleRank) na) Zc)) c Subtype.val (fun x => e x.val) ω δ v p) :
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
  obtain ⟨f,p',L,G₀,inj,full,groundF,jp',_,pw,low,acc,eval⟩ :=
    remark_2_16_named C nb na h data up lower gen ground proj hg pe graph range
  have tr := v_transitive_l I data.middleRank
  have n := models_of_elementary pe (rt_model_ext_l Z.1 tr na) Zc
  have eq : p' = p := pe.injective_l Zc.1 n.1 (Subtype.ext (jp'.trans jp.symm))
  subst p'
  let X : (M).Domain := ⟨f L,(h.collapse.iso.function.bound_l pw).2⟩
  have jX : (j X).val = a.low :=
    h.inj (h.collapse.inverse_eq (graph X) ((h.collapse.converse _ _).mpr pw))
  obtain ⟨κ,top,ent⟩ := h.named_double_successor C nb na graph range data up gen
  have fi (x : (N).Domain) y : D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have θ (y) : D.mem y a.thetaRank ↔ ∃ t : (N).Domain, t.val = y :=
    ⟨fun a => ⟨⟨y,a⟩,rfl⟩,fun ⟨t,ht⟩ => ht ▸ t.property⟩
  have fl (x : (M).Domain) y : (W).mem y x.val ↔ ∃ t : (M).Domain, (M).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,h.collapse.transitive _ x.property _ a⟩,a,rfl⟩,
      fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have graph' (x : (M).Domain) y : Rd_entry_d x.val y σ ↔ y = e (j x).val :=
    ⟨fun h' => h.collapse.inverse_eq h' (graph x),fun h' => h'.symm ▸ graph x⟩
  obtain ⟨m,mi,fm,groundM,aligned⟩ := Seed.graph_two_windows pe n c C Subtype.val
    (fun _ _ eq => Subtype.ext eq) fi data top jX (preserves_zf_l up.order Z gen)
    θ cut tower g reg strong lower hg e h.inj h.full Subtype.val
    (fun _ _ eq => Subtype.ext eq) fl branches graph' f inj full groundF eval (L := L) (U := G₀) rfl low acc
  exact ⟨κ,m,f,top,ent,mi,fm,groundM,inj,full,groundF,aligned⟩

omit data

theorem CollapsedSide.graph_alternatives_of_cover (A : a.Data I)
    (cover : ∀ x, D.mem x a.thetaRank → ∃ s, unionK D K s ∧
      D.mem s a.smallPower ∧ D.mem x s)
    (cut : (j δ).val = a.delta)
    (tower : Tower Ic a.kind ω δ v p r)
    (full : a.kind = .full → d = e a.delta)
    (count : a.kind = .countable → ∀ x, Seed.Coded M N j δ x) :
    Seed.GraphAlternatives (j := j) (ZF.modelsKP (models_of_elementary pe
      (rt_model_ext_l Z.1 (v_transitive_l I A.middleRank) na) Zc)) c Subtype.val (fun x => e x.val) ω δ v p := by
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
    · have de := (h.collapse.converse _ _).mp (graph δ)
      rw [cut] at de
      have bd := h.collapse.iso.function.bound_l h.height
      have deq := h.collapse.iso.function.2.2 _ bd.1 _ δ.property _ bd.2 de h.height
      exact deq.trans ((full eq).trans (congrArg e cut).symm)
    · have θ (y) : D.mem y a.thetaRank ↔ ∃ t : (N).Domain, t.val = y :=
        ⟨fun a => ⟨⟨y,a⟩,rfl⟩,fun ⟨t,ht⟩ => ht ▸ t.property⟩
      have win : Seed.GroundWindow D N M Subtype.val j a δ K :=
        ⟨fun _ _ he => Subtype.ext he,fi,θ,cut,range⟩
      intro x
      obtain ⟨s, su, sp, xs⟩ := cover _ x.property
      obtain ⟨sub, small⟩ := (A.measureData.space s).mp sp
      have lt := A.thetaRegular.isCardinal.1.transitive
        a.lowHeight A.thetaAbove a.delta (A.toRankData.delta_low Z)
      obtain ⟨sv, i, f, hi, fv, hf⟩ := Seed.small_in_rank Z A.thetaRegular
        A.regular.isCardinal lt A.middleRank sub small
      obtain ⟨Y, hY⟩ := (win.range ⟨s,sv⟩).mpr su
      obtain ⟨F₀,rfl⟩ := (θ _).mp fv
      rw [← cut] at hi
      obtain ⟨b, hb, rfl⟩ := (fi _ _).mp hi
      refine ⟨Y,?_,b,hb,F₀,?_⟩
      · rw [hY]
        exact xs
      · rw [hY]
        exact Seed.reflect_injection _ (ZF.modelsKP Z) win.inj win.full hf

/-- Equality Υ for either tower. The only coding input left is specific
to the countable tower and can be discarded entirely for the full tower. -/
theorem CollapsedSide.graph_upsilon_of_cover (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (cover : ∀ x, D.mem x a.thetaRank → ∃ s, unionK D K s ∧ D.mem s a.smallPower ∧ D.mem x s)
    (up : a.Upper I W₀ P R) (gen : Generic_d D P R P K) (ground : ∀ x, Gval_d D P R P K x (e x))
    (lower : a.Lower I T Q S) (proj : ProjectedOn a I K H Q) (hg : Generic_d D Q S Q H)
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
  have alt := h.graph_alternatives_of_cover C nb na pe graph range c A cover cut tower full count
  exact h.graph_upsilon C nb na pe graph range c A.toRankData up gen ground lower proj hg jp cut
    tower g reg lim alt

end UltimateL.CoveringInternal
