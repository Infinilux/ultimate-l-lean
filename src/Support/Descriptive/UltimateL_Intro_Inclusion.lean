import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.InnerModel.TransitiveClass

/-!
# Transitive inclusion of two models and the size cut

A model inclusion is *not* assumed elementary. In particular an ordinal
which is a cardinal on the inside need not remain one in the ambient model.
We prove the bounded size calculation needed for the weak-extender argument
using graphs coded in the two models, not injections of their Lean domains.
-/

open YesMetaZFC SetTheory SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

namespace UltimateL.Intro

universe u v

variable {M : Structure.{u}} {N : Structure.{u}} {V : Structure.{v}}

/-- Use the same internal Kuratowski pairs throughout. -/
noncomputable abbrev pairs (z : M.Models ZFC) : kpair_convention_l.Interpretation M :=
  kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- The size cut on the *internal* powerset, given by an internal bijection. -/
def Small (z : M.Models ZFC) (κ x : M.Domain) : Prop :=
  ∃ α, M.mem α κ ∧ M.Equinumerous (pairs z) α x

/-- An internal code for P_κ(γ). -/
def SmallPower (z : M.Models ZFC) (κ γ D : M.Domain) : Prop :=
  ∀ x, M.mem x D ↔ M.MemberSubset x γ ∧ Small z κ x

theorem smallPower_exists (z : M.Models ZFC) (κ γ : M.Domain) :
    ∃ D, SmallPower z κ γ D := by
  have hZF := ZFC.models_zf_l z
  let I := pairs z
  obtainₛ D, hD := ⟪x ∈ 𝒫(γ) | ∃ α ∈ κ, Formula.satisfies_equinumerous_iff(α, x)⟫ using I
  exact ⟨D, hD⟩

/-- An end-extension embedding of the membership structures. No elementarity,
outer well-foundedness, agreement on powersets, or external choice assumed. -/
structure Inclusion (N : Structure.{u}) (V : Structure.{v}) where
  inside : N.Models ZFC
  outside : V.Models ZFC
  map : N.Domain → V.Domain
  injective : Function.Injective map
  full : ∀ a y, V.mem y (map a) ↔ ∃ x, N.mem x a ∧ map x = y

namespace Inclusion
variable (e : Inclusion N V)

/-- The standard YesMetaZFC notion of an inner model also has all ordinals.
This extra clause will follow from the weak extender condition itself. -/
def ofInner (n : N.Models ZFC) (v : V.Models ZFC) {f : N.Domain → V.Domain}
    (h : Im_d (M := V) (N := N) f) : Inclusion N V :=
  ⟨n, v, f, h.inj, h.full⟩

theorem inKP (e : Inclusion N V) : N.Models KP := ZF.modelsKP (ZFC.models_zf_l e.inside)
theorem outKP (e : Inclusion N V) : V.Models KP := ZF.modelsKP (ZFC.models_zf_l e.outside)

theorem mem {a b} : V.mem (e.map a) (e.map b) ↔ N.mem a b :=
  KP.kp_mem_image_l e.map e.injective e.full

theorem preimage {a y} (h : V.mem y (e.map a)) : ∃ x, N.mem x a ∧ e.map x = y :=
  (e.full _ _).mp h

theorem subset {a b} (h : N.MemberSubset a b) :
    V.MemberSubset (e.map a) (e.map b) :=
  KP.kp_sub_image_l e.map e.full h

theorem subset_iff {a b} : V.MemberSubset (e.map a) (e.map b) ↔ N.MemberSubset a b :=
  ⟨fun h _ hx => e.mem.mp (h _ (e.mem.mpr hx)), e.subset⟩

theorem ordinal_iff {a} : V.IsOrdinal (e.map a) ↔ N.IsOrdinal a :=
  (KP.kp_ord_image_l e.inKP e.outKP e.map e.injective e.full).symm

theorem entry {i s f} (h : Rd_entry_d (M := N) i s f) :
    Rd_entry_d (M := V) (e.map i) (e.map s) (e.map f) :=
  KP.kp_edge_image_l e.inKP e.outKP e.map e.injective e.full h

/-- Internal sequences of measure-one sets still take values in the
ambient measure, even when that measure has more members. -/
theorem function_into {a b f B} (hf : Fn0_d (M := N) a b f)
    (hb : V.MemberSubset (e.map b) B) :
    Fn0_d (M := V) (e.map a) B (e.map f) := by
  have g := KP.kp_function_from_to_image_l e.inKP e.outKP e.map e.injective e.full
    (fn0_function_l e.inKP hf)
  refine fn0_of_function_l e.outKP ⟨g.1, g.2.1, ?_⟩
  intro x hx
  obtain ⟨v, hv, h⟩ := g.2.2 x hx
  exact ⟨v, hb _ hv, h⟩

theorem equinumerous {a b} (h : N.Equinumerous (pairs e.inside) a b) :
    V.Equinumerous (pairs e.outside) (e.map a) (e.map b) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨e.map f, KP.kp_bijection_image_l e.inKP e.outKP e.map e.injective e.full hf⟩

theorem cardinal_down {κ} (h : V.IsCardinal (pairs e.outside) (e.map κ)) :
    N.IsCardinal (pairs e.inside) κ :=
  KP.kp_cardinal_reflect_l e.inKP e.outKP e.map e.injective e.full h

/-- Uncountability descends; the ordinals of the models need not be standard. -/
theorem uncountable_down {κ ω} (hω : V.IsOmega ω)
    (hκ : V.IsUncountableCardinal (pairs e.outside) ω (e.map κ)) :
    ∃ w, N.IsOmega w ∧ N.IsUncountableCardinal (pairs e.inside) w κ := by
  obtain ⟨w, hw⟩ := ZF.exists_omega (ZFC.models_zf_l e.inside)
  have eq := KP.kp_omega_image_eq_l e.inKP e.outKP e.map e.injective e.full hw hω
  exact ⟨w, hw, e.cardinal_down hκ.1, e.mem.mp (eq.symm ▸ hκ.2)⟩

/-- If κ remains a cardinal outside, no internal set changes sides of
the cut “cardinality < κ”. The proof allows collapsing smaller cardinals. -/
theorem small_iff {κ x} (hc : V.IsCardinal (pairs e.outside) (e.map κ)) :
    Small e.outside (e.map κ) (e.map x) ↔ Small e.inside κ x := by
  constructor
  · rintro ⟨β, hβ, hβx⟩
    have k := ZF.modelsKP (ZFC.models_zf_l e.inside)
    have z := ZFC.models_zf_l e.outside
    let I := pairs e.outside
    obtain ⟨α, hα, hαx⟩ := ZFC.cardinal_rep_l (pairs e.inside) e.inside x
    have hαβ := (e.equinumerous hαx).trans z I (hβx.symm z I)
    have notLE (sub : N.MemberSubset κ α) : False := by
      obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection z I (e.subset sub)
      obtain ⟨g, hg⟩ := hαβ
      obtain ⟨h, hh⟩ := ZF.exists_compositionInjection z I hf hg.1
      obtain ⟨l, hl⟩ := ZF.exists_inclusionInjection z I (hc.1.transitive β hβ)
      exact hc.2 β hβ (ZF.equinumerous_of_injections z I hl hh)
    rcases KP.ordinal_trichotomy_l k hα.1 (e.cardinal_down hc).1 with eq | lt | gt
    · subst α
      exact (notLE (fun _ h => h)).elim
    · exact ⟨α, lt, hαx⟩
    · exact (notLE (hα.1.transitive _ gt)).elim
  · rintro ⟨α, hα, hαx⟩
    exact ⟨e.map α, e.mem.mpr hα, e.equinumerous hαx⟩

/-- `P_κ(γ)^N` is exactly the trace of `P_κ(γ)^V` on the inner model.
The equality is not postulated in the definition of a weak extender. -/
theorem smallPower_trace {κ γ D E} (hc : V.IsCardinal (pairs e.outside) (e.map κ))
    (hd : SmallPower e.inside κ γ D)
    (he : SmallPower e.outside (e.map κ) (e.map γ) E) (y : V.Domain) :
    V.mem y (e.map D) ↔ V.mem y E ∧ ∃ x, e.map x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := e.preimage hy
    obtain ⟨h₁, h₂⟩ := (hd _).mp hx
    exact ⟨(he _).mpr ⟨e.subset h₁, (e.small_iff hc).mpr h₂⟩, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    obtain ⟨h₁, h₂⟩ := (he _).mp hy
    exact e.mem.mpr ((hd _).mpr ⟨e.subset_iff.mp h₁, (e.small_iff hc).mp h₂⟩)

end Inclusion

end UltimateL.Intro
