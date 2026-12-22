import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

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
  injective : ∀ {a b}, map a = map b → a = b
  mem : ∀ {a b}, V.mem (map a) (map b) ↔ N.mem a b
  preimage : ∀ {a y}, V.mem y (map a) → ∃ x, N.mem x a ∧ map x = y

private theorem ordinal_of_linear (k : M.Models KP) {a : M.Domain}
    (h : M.TransitiveSet a) (l : M.MembershipLinearOrder a) : M.IsOrdinal a := by
  refine ⟨h, l, ?_⟩
  intro s sub ne
  obtain ⟨m, hm, hmin⟩ := KP.mem_minimal_exists_d k ne
  refine ⟨m, hm, ?_⟩
  intro x hx
  rcases l.compare m (sub _ hm) x (sub _ hx) with hmx | hmx | hxm
  · exact Or.inl hmx
  · exact Or.inr hmx
  · exact (hmin x hx hxm).elim

namespace Inclusion

variable (e : Inclusion N V)

theorem subset {a b} (h : N.MemberSubset a b) :
    V.MemberSubset (e.map a) (e.map b) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := e.preimage hy
  exact e.mem.mpr (h x hx)

theorem subset_iff {a b} : V.MemberSubset (e.map a) (e.map b) ↔ N.MemberSubset a b :=
  ⟨fun h _ hx => e.mem.mp (h _ (e.mem.mpr hx)), e.subset⟩

theorem transitive_iff {a} : V.TransitiveSet (e.map a) ↔ N.TransitiveSet a := by
  constructor
  · exact fun h x hx => e.subset_iff.mp (h _ (e.mem.mpr hx))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := e.preimage hy
    exact e.subset (h _ hx)

theorem ordinal_iff {a} : V.IsOrdinal (e.map a) ↔ N.IsOrdinal a := by
  have n := ZF.modelsKP (ZFC.models_zf_l e.inside)
  have v := ZF.modelsKP (ZFC.models_zf_l e.outside)
  constructor
  · intro h
    have l := h.wellOrder.linear
    refine ordinal_of_linear n (e.transitive_iff.mp h.transitive)
      ⟨fun x _ => KP.mem_irrefl_d n x, ?_, ?_⟩
    · intro x hx y hy z hz xy yz
      exact e.mem.mp (l.trans _ (e.mem.mpr hx) _ (e.mem.mpr hy) _ (e.mem.mpr hz)
        (e.mem.mpr xy) (e.mem.mpr yz))
    · intro x hx y hy
      rcases l.compare _ (e.mem.mpr hx) _ (e.mem.mpr hy) with eq | xy | yx
      · have he : x = y := e.injective (v.1.eq_of_same_members _ _ eq)
        subst y
        exact Or.inl (fun _ => Iff.rfl)
      · exact Or.inr (Or.inl (e.mem.mp xy))
      · exact Or.inr (Or.inr (e.mem.mp yx))
  · intro h
    have l := h.wellOrder.linear
    refine ordinal_of_linear v (e.transitive_iff.mpr h.transitive)
      ⟨fun x _ => KP.mem_irrefl_d v x, ?_, ?_⟩
    · intro x hx y hy z hz xy yz
      obtain ⟨x', hx', rfl⟩ := e.preimage hx
      obtain ⟨y', hy', rfl⟩ := e.preimage hy
      obtain ⟨z', hz', rfl⟩ := e.preimage hz
      exact e.mem.mpr (l.trans _ hx' _ hy' _ hz' (e.mem.mp xy) (e.mem.mp yz))
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := e.preimage hx
      obtain ⟨y', hy', rfl⟩ := e.preimage hy
      rcases l.compare x' hx' y' hy' with eq | xy | yx
      · have he : x' = y' := n.1.eq_of_same_members _ _ eq
        subst y'
        exact Or.inl (fun _ => Iff.rfl)
      · exact Or.inr (Or.inl (e.mem.mpr xy))
      · exact Or.inr (Or.inr (e.mem.mpr yx))

theorem limit_down {a} (h : V.IsLimitOrdinal (e.map a)) : N.IsLimitOrdinal a := by
  obtain ⟨y, hy⟩ := h.2.1
  obtain ⟨b, hb, _⟩ := e.preimage hy
  refine ⟨e.ordinal_iff.mp h.1, ⟨b, hb⟩, ?_⟩
  intro c hc
  obtain ⟨d, hd, hcd⟩ := h.2.2 _ (e.mem.mpr hc)
  obtain ⟨d', hd', rfl⟩ := e.preimage hd
  exact ⟨d', hd', e.mem.mp hcd⟩

theorem pair {p a b} (h : Pair_d N p a b) :
    Pair_d V (e.map p) (e.map a) (e.map b) := by
  intro z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := e.preimage hz
    exact ((h _).mp hz').imp (congrArg e.map) (congrArg e.map)
  · rintro (rfl | rfl)
    · exact e.mem.mpr ((h _).mpr (Or.inl rfl))
    · exact e.mem.mpr ((h _).mpr (Or.inr rfl))

theorem kpair {p a b} (h : KPair_d N p a b) :
    KPair_d V (e.map p) (e.map a) (e.map b) := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  refine ⟨e.map s, e.map t, ?_, e.pair ht, e.pair hp⟩
  intro z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := e.preimage hz
    exact congrArg e.map ((hs _).mp hz')
  · rintro rfl
    exact e.mem.mpr ((hs _).mpr rfl)

theorem entry {i s f} (h : Rd_entry_d (M := N) i s f) :
    Rd_entry_d (M := V) (e.map i) (e.map s) (e.map f) := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨e.map p, e.kpair hp, e.mem.mpr hf⟩

/-- Any external entry of a mapped function graph comes from an internal
entry, even if the ambient codomain has extra members. -/
theorem entry_preimage {a b f i s} (hf : Fn0_d (M := N) a b f)
    (h : Rd_entry_d (M := V) i s (e.map f)) :
    ∃ i' s', N.mem i' a ∧ N.mem s' b ∧ Rd_entry_d (M := N) i' s' f ∧
      e.map i' = i ∧ e.map s' = s := by
  obtain ⟨p, hp, hpf⟩ := h
  obtain ⟨p', hp', rfl⟩ := e.preimage hpf
  obtain ⟨i', hi', s', hs', hk⟩ := hf.1 _ hp'
  obtain ⟨hi, hs⟩ := kpair_injective_l V (e.kpair hk) hp
  exact ⟨i', s', hi', hs', ⟨p', hk, hp'⟩, hi, hs⟩

theorem entry_down {a b f i s} (hf : Fn0_d (M := N) a b f)
    (h : Rd_entry_d (M := V) (e.map i) (e.map s) (e.map f)) :
    Rd_entry_d (M := N) i s f := by
  obtain ⟨i', s', _, _, h', hi, hs⟩ := e.entry_preimage hf h
  cases e.injective hi
  cases e.injective hs
  exact h'

theorem function_into {a b f B} (hf : Fn0_d (M := N) a b f)
    (hb : V.MemberSubset (e.map b) B) :
    Fn0_d (M := V) (e.map a) B (e.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := e.preimage hp
    obtain ⟨i, hi, s, hs, hk⟩ := hf.1 _ hp'
    exact ⟨e.map i, e.mem.mpr hi, e.map s, hb _ (e.mem.mpr hs), e.kpair hk⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := e.preimage hx
    obtain ⟨s, hs, h⟩ := hf.2.1 _ hi
    exact ⟨e.map s, hb _ (e.mem.mpr hs), e.entry h⟩
  · intro x _ y _ z _ hxy hxz
    obtain ⟨i, s, hi, hs, h, rfl, rfl⟩ := e.entry_preimage hf hxy
    obtain ⟨j, t, _, ht, k, hji, rfl⟩ := e.entry_preimage hf hxz
    cases e.injective hji
    exact congrArg e.map (hf.2.2 _ hi _ hs _ ht h k)

theorem injection {a b f} (hf : N.IsSetInjectionFromTo (pairs e.inside) f a b) :
    V.IsSetInjectionFromTo (pairs e.outside) (e.map f) (e.map a) (e.map b) := by
  have h := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l e.inside)) hf.1
  refine ⟨fn0_function_l _ (e.function_into h (fun _ hx => hx)), ?_⟩
  intro x y z hx hy
  obtain ⟨i, s, _, _, h₁, rfl, rfl⟩ := e.entry_preimage h hx
  obtain ⟨j, t, _, _, h₂, rfl, eq⟩ := e.entry_preimage h hy
  cases e.injective eq
  exact congrArg e.map (hf.2 _ _ _ h₁ h₂)

theorem equinumerous {a b} (h : N.Equinumerous (pairs e.inside) a b) :
    V.Equinumerous (pairs e.outside) (e.map a) (e.map b) := by
  obtain ⟨f, hf, onto⟩ := h
  refine ⟨e.map f, e.injection hf, ?_⟩
  intro y hy
  obtain ⟨y', hy', rfl⟩ := e.preimage hy
  obtain ⟨i, hi, h'⟩ := onto _ hy'
  exact ⟨e.map i, e.mem.mpr hi, e.entry h'⟩

theorem cardinal_down {κ} (h : V.IsCardinal (pairs e.outside) (e.map κ)) :
    N.IsCardinal (pairs e.inside) κ :=
  ⟨e.ordinal_iff.mp h.1, fun _ hα he => h.2 _ (e.mem.mpr hα) (e.equinumerous he)⟩

/-- Uncountability descends; the ordinals of the models need not be standard. -/
theorem uncountable_down {κ ω} (hω : V.IsOmega ω)
    (hκ : V.IsUncountableCardinal (pairs e.outside) ω (e.map κ)) :
    ∃ w, N.IsOmega w ∧ N.IsUncountableCardinal (pairs e.inside) w κ := by
  obtain ⟨u, hu, rfl⟩ := e.preimage hκ.2
  have hZF := ZFC.models_zf_l e.inside
  have k := ZF.modelsKP hZF
  have lim := e.limit_down (hω.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l e.outside)))
  obtain ⟨w, hw⟩ := ZF.exists_omega hZF
  have sub := hw.subset_limitOrdinal k lim
  have hc := e.cardinal_down hκ.1
  refine ⟨w, hw, hc, ?_⟩
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with eq | lt | gt
  · exact eq.symm ▸ hu
  · exact hc.1.transitive _ hu _ lt
  · exact (KP.mem_irrefl_d k u (sub _ gt)).elim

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
