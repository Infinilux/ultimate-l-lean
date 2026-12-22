import UltimateL_Intro_Measure

/-!
# Weak extender models and the inference used in Poveda, Corollary 3.9

The trace and concentration clauses are those of Woodin, *In Search of
Ultimate-L*, Definition 3.5 (https://doi.org/10.1017/bsl.2016.34).
We use the formulation of supercompactness by fine, normal, κ-complete
ultrafilters, for every ordinal γ > κ. No comparison with an elementary
embedding definition of supercompactness is assumed or claimed.
-/

open YesMetaZFC SetTheory SetTheory.InnerModel SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Definitional.Project

namespace UltimateL.Intro

universe u v
variable {M : Structure.{u}} {N : Structure.{u}} {V : Structure.{v}}

section Syntax
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallPowerCode / smallPower_m (κ γ D) in M using I :=
  ⟪∀ x, x ∈ D ↔ x ⊆ γ ∧ ∃ α ∈ κ, Formula.satisfies_equinumerous_iff(α, x)⟫

set_predicate SupercompactAt / supercompact_m (κ) in M using I :=
  ⟪(∃ ω, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) ∧
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) → κ ∈ γ →
      ∃ D U, SmallPowerCode(κ, γ, D) ∧ Measure(κ, γ, D, U)⟫

set_predicate HasSupercompact / hasSupercompact_m () bound in M using I :=
  ⟪∃ κ, SupercompactAt(κ)⟫

end Syntax

/-- The *closed object-language sentence*, not merely a Lean predicate. -/
noncomputable def supercompactSentence : Sentence :=
  Sentence.ofFormula hasSupercompact_m hasSupercompact_m_freeClosed

theorem satisfies_supercompact (z : M.Models ZFC) :
    M.SatisfiesSentence supercompactSentence ↔ ∃ κ, SupercompactAt (pairs z) κ := by
  have E : Extensional M := (ZFC.models_zf_l z).1
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨x⟩ := M.nonempty
    exact (HasSupercompact_sp_rule (pairs z) E ⟨Fin.elim0, fun _ => x⟩).mp (h (fun _ => x))
  · exact fun h f => (HasSupercompact_sp_rule (pairs z) E ⟨Fin.elim0, f⟩).mpr h

namespace Inclusion
variable (e : Inclusion N V)

/-- Woodin 3.5, at an uncountable cardinal. `A` codes N ∩ P_κ(γ) in V;
`u` is an actual N-set whose image codes W ∩ N. Both conditions refer
to the same W, for every *external* ordinal γ above the image of κ. -/
def WeakExtender (κ : N.Domain) : Prop :=
  (∃ ω, V.IsOmega ω ∧ V.IsUncountableCardinal (pairs e.outside) ω (e.map κ)) ∧
  ∀ γ, V.IsOrdinal γ → V.mem (e.map κ) γ →
    ∃ E W A u, SmallPower e.outside (e.map κ) γ E ∧ Measure (M := V) (e.map κ) γ E W ∧
      V.mem A W ∧ (∀ y, V.mem y A ↔ V.mem y E ∧ ∃ x, e.map x = y) ∧
      (∀ y, V.mem y (e.map u) ↔ V.mem y W ∧ ∃ x, e.map x = y)

theorem trace_of_intersection {u W}
    (h : ∀ y, V.mem y (e.map u) ↔ V.mem y W ∧ ∃ x, e.map x = y) :
    e.Trace u W := by
  intro s
  exact ⟨fun hs => ((h _).mp (e.mem.mpr hs)).1,
    fun hs => e.mem.mp ((h _).mpr ⟨hs, s, rfl⟩)⟩

variable {e} {κ : N.Domain}

/-- Transitivity plus the concentration and fineness clauses already imply
that the image contains every ordinal. No ordinals-in-range axiom is needed. -/
theorem WeakExtender.inner (h : e.WeakExtender κ) :
    Im_d (M := V) (N := N) e.map := by
  refine ⟨e.injective, e.full, ?_⟩
  intro α ha
  obtain ⟨_, _, hc, _⟩ := h.1
  rcases KP.ordinal_trichotomy_l e.outKP hc.1 ha with eq | lt | gt
  · exact ⟨κ, eq⟩
  · obtain ⟨γ, hγ, hs⟩ := KP.ordinal_successor_l e.outKP ha
    have ag := hs.predecessor_mem
    obtain ⟨_, _, A, _, _, hw, hA, hA', _⟩ := h.2 γ hγ (hγ.transitive _ ag _ lt)
    obtain ⟨Y, hy, hy'⟩ := hw.2.1 α ag
    obtain ⟨C, hc, ca, cy⟩ := hw.1.1.2.2.2 A Y hA hy
    obtain ⟨x, hx⟩ := hw.1.2.1 C hc
    obtain ⟨x', hxx'⟩ := ((hA' x).mp (ca x hx)).2
    obtain ⟨a, _, eqa⟩ := e.preimage (hxx'.symm ▸ ((hy' x).mp (cy x hx)).2)
    exact ⟨a, eqa⟩
  · obtain ⟨a, _, ea⟩ := e.preimage gt
    exact ⟨a, ea⟩

theorem WeakExtender.outside_supercompact (h : e.WeakExtender κ) :
    SupercompactAt (pairs e.outside) (e.map κ) := by
  refine ⟨h.1, ?_⟩
  intro γ hγ hk
  obtain ⟨E, W, _, _, he, hw, _⟩ := h.2 _ hγ hk
  exact ⟨E, W, he, hw⟩

/-- For every height in N, the trace is a supercompactness measure in N.
The proof obtains the smaller support by Separation and derives concentration
on *that very support* from the external concentration clause. -/
theorem WeakExtender.measure_inside (h : e.WeakExtender κ) {γ}
    (hγ : N.IsOrdinal γ) (hk : N.mem κ γ) :
    ∃ d u, SmallPower e.inside κ γ d ∧ Measure (M := N) κ γ d u := by
  obtain ⟨_, _, hc, _⟩ := h.1
  obtain ⟨E, W, A, u, he, hw, ha, ha', hu⟩ :=
    h.2 _ (e.ordinal_iff.mpr hγ) (e.mem.mpr hk)
  obtain ⟨d, hd⟩ := smallPower_exists e.inside κ γ
  have shared := e.smallPower_trace hc hd he
  have same : e.map d = A := (ZFC.models_zf_l e.outside).1.eq_of_same_members _ _
    (fun y => (shared y).trans (ha' y).symm)
  have support : e.Support d E := by
    intro x
    exact ⟨fun hx => ((shared _).mp (e.mem.mpr hx)).1,
      fun hx => e.mem.mp ((shared _).mpr ⟨hx, x, rfl⟩)⟩
  exact ⟨d, u, hd, e.trace_measure hw support (e.trace_of_intersection hu) (same.symm ▸ ha)⟩

/-- The inference “in particular, N sees δ as supercompact” in the proof
of Poveda 3.9. No Tower Sealing or Ultimate-L premise is used here. -/
theorem WeakExtender.inside_supercompact (h : e.WeakExtender κ) :
    SupercompactAt (pairs e.inside) κ := by
  obtain ⟨_, hw, hc⟩ := h.1
  exact ⟨e.uncountable_down hw hc, fun _ hγ hk => h.measure_inside hγ hk⟩

theorem WeakExtender.satisfies (h : e.WeakExtender κ) :
    N.SatisfiesSentence supercompactSentence :=
  (satisfies_supercompact e.inside).mpr ⟨κ, h.inside_supercompact⟩

end Inclusion
end UltimateL.Intro
