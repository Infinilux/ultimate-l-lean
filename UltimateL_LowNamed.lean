import UltimateL_ProjectedOn

/-!
# Remark 2.16 on the two internal posets

We use the actual low carrier.  The computed name images, rather than
the uniqueness of arbitrary external membership-preserving maps, locate
the small generic extension inside the large one.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u
variable {M N : Structure.{u}} {a : Parameters M}
    (C : M.Models ZFC) {K H : M.Domain → Prop} {P R Q S W J : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "T" => extension_l M (ZFC.models_zf_l C) Q S Q H
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem upper_preimage {B : N.Domain} (nb : Nonempty {x // N.mem x B})
    (na : Nonempty {x // M.mem x a.thetaRank})
    (data : a.RankData I) (up : a.Upper I W P R)
    (gen : Generic_d M P R P K)
    {j : (rt_model_l B nb).Domain → (rt_model_l a.thetaRank na).Domain}
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val)
    (x : M.Domain) (hx : x ∈ a.lowNames) : ∃ b, (j b).val = x := by
  have xt := v_transitive_l _ data.middleRank _
    (ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove) _ (data.lowInside x hx)
  obtain ⟨p, hp⟩ := gen.inhabited
  have named := (up.sound Z (gen.proper p hp).1).2.1 x (a.names_sub x hx)
  obtain ⟨b, hb⟩ := (range ⟨x, xt⟩).mpr ⟨p, hp, named⟩
  exact ⟨b, congrArg Subtype.val hb⟩

variable {e : M.Domain → (extension_l M (ZFC.models_zf_l C) P R P K).Domain}
    {U Y B π σ d : (extension_l M (ZFC.models_zf_l C) P R P K).Domain}
    (nb : Nonempty {x // (extension_l M (ZFC.models_zf_l C) P R P K).mem x B})
    (na : Nonempty {x // M.mem x a.thetaRank})
    (h : CollapsedSide (N := extension_l M (ZFC.models_zf_l C) P R P K) a K e U Y B π σ d)
local notation "D" => rt_model_l B nb
local notation "V" => rt_model_l a.thetaRank na

include h in
theorem remark_2_16_named (data : a.RankData I)
    (up : a.Upper I W P R) (lo : a.Lower I J Q S)
    (gen : Generic_d M P R P K) (ground : ∀ x, Gval_d M P R P K x (e x))
    (proj : ProjectedOn a I K H Q) (hg : Generic_d M Q S Q H)
    {j : (D).Domain → (V).Domain} (pe : Pe_d (M := D) (N := V) j)
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK M K x.val) :
    ∃ (i : (T).Domain → (E).Domain) (p : (D).Domain) (A G₀ : (T).Domain),
      Function.Injective i ∧
      (∀ x y, (E).mem y (i x) ↔ ∃ b, (T).mem b x ∧ i b = y) ∧
      (∀ x y, Gval_d M Q S Q H x y → i y = e x) ∧
      (j p).val = a.tower ∧ (T).TransitiveSet A ∧ Rd_entry_d (e a.low) (i A) π ∧
      (∀ x, unionK M H x ↔ ∃ b : (D).Domain, (E).mem b.val (i A) ∧ (j b).val = x) ∧
      (∀ x, (E).mem x (i G₀) ↔ ∃ b, Induced D V j p b ∧ b.val = x) ∧
      ∃ h₀, (∀ y, (E).mem y h₀ ↔ ∃ r, H r ∧ e r = y) ∧ Evaluates M (E) Q S Q H e h₀ i := by
  have n := preserves_zf_l up.order Z gen
  have t := preserves_zf_l lo.order Z hg
  obtain ⟨i, inj, full, fixes, ev⟩ := proj.inclusion C data up lo gen hg h.inj h.full ground
  obtain ⟨p, jp⟩ := upper_preimage C nb na data up gen range a.tower (by simp [Parameters.lowNames])
  obtain ⟨L, V₀, f, g, hl, _, pw, _, c, cut, _⟩ := h.lower
  obtain ⟨r, hr⟩ := hg.inhabited
  obtain ⟨v, checks, fv, _⟩ := check_map_l lo.order Z hg hr
  have old x : Gval_d M Q S Q H x (v x) := (gval_check_map_l lo.order Z hg hr v checks x _).mpr rfl
  obtain ⟨Hval, val, _⟩ := hg.value_set_l Z lo.order v old
  obtain ⟨l, un⟩ := KP.exists_union (ZF.modelsKP t) Hval
  have image : RealizesUnion M (E) e H (i l) := by
    intro x
    constructor
    · intro hx
      obtain ⟨b, bl, rfl⟩ := (full l x).mp hx
      obtain ⟨y, yh, by'⟩ := (un b).mp bl
      obtain ⟨X, hX, rfl⟩ := (val _).mp yh
      obtain ⟨m, mx, rfl⟩ := (fv X b).mp by'
      exact ⟨m, ⟨X, hX, mx⟩, (fixes m _ (old m)).symm⟩
    · rintro ⟨m, ⟨X, hx, mx⟩, rfl⟩
      exact (full _ _).mpr ⟨v m, (un _).mpr ⟨v X, (val _).mpr ⟨X, hx, rfl⟩,
        (fv _ _).mpr ⟨m, mx, rfl⟩⟩, fixes m _ (old m)⟩
  have same := proj.union C data up lo gen
  have li : i l = L := by
    apply n.1.eq_of_spec_l image
    intro x
    constructor
    · intro hx
      obtain ⟨xu,xl⟩ := (hl x).mp hx
      obtain ⟨m, hm, rfl⟩ := (h.realized _).mp xu
      exact ⟨m,(same _).mpr ⟨hm,(image_member_l e h.inj h.full).mp xl⟩,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨mu,ml⟩ := (same m).mp hm
      exact (hl _).mpr ⟨(h.realized _).mpr ⟨m,mu,rfl⟩,(image_member_l e h.inj h.full).mpr ml⟩
  obtain ⟨G₀, code⟩ := h.recover_induced nb na Z n data pe graph range hl c cut jp t i inj full li
    (fixes a.tower _ (old _))
  subst L
  obtain ⟨A, _, tr, _, rfl, _⟩ := recover_collapse i inj full t n c
  refine ⟨i,p,A,G₀,inj,full,fixes,jp,tr,pw,?_,code,ev⟩
  intro x
  constructor
  · intro hx
    have xl := ((same x).mp hx).2
    have xt := v_transitive_l _ data.middleRank _
      (ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove) _ xl
    obtain ⟨b,bw,eq⟩ := (h.inverse_low nb na graph pw ⟨x,xt⟩).mpr ((same x).mp hx)
    exact ⟨b,bw,congrArg Subtype.val eq⟩
  · rintro ⟨b,bw,rfl⟩
    exact (same _).mpr ((h.inverse_low nb na graph pw _).mp ⟨b,bw,rfl⟩)

end UltimateL.CoveringInternal
