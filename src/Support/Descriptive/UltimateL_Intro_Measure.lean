import UltimateL_Intro_Inclusion

/-!
# The trace of a supercompactness measure

Normality is expressed by closure under diagonal intersections. Tests of
completeness and normality are *sets in the model*, using YesMetaZFC's
Kuratowski function graphs. Restriction to a measure-one carrier is essential:
the complement in the smaller carrier is not the ambient complement.
-/

open YesMetaZFC SetTheory SetTheory.InnerModel SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Definitional.Project

namespace UltimateL.Intro

universe u v
variable {M : Structure.{u}} {N : Structure.{u}} {V : Structure.{v}}

set_predicate Fine / fine_m (γ D U) in M :=
  ⟪∀ a ∈ γ, ∃ s ∈ U, ∀ x, x ∈ s ↔ x ∈ D ∧ a ∈ x⟫

/-- The diagonal intersection consists of the x in D with x ∈ F(i)
for every i ∈ x. This is the usual diagonal normality on P_κ(γ). -/
set_predicate Normal / normal_m (γ D U) in M :=
  ⟪∀ F, Fn0_d(γ, U, F) → ∃ s ∈ U, ∀ x, x ∈ s ↔ x ∈ D ∧ Ed_all_d(x, U, F, x)⟫

set_predicate Measure / measure_m (κ γ D U) in M :=
  ⟪FilterZF.maximal_sat_d(D, U) ∧ Fine(γ, D, U) ∧ Ed_complete_d(κ, D, U) ∧ Normal(γ, D, U)⟫

namespace Inclusion
variable (e : Inclusion N V)

/-- `u` codes the trace of W in the inner model, not a copy of all of W. -/
def Trace (u : N.Domain) (W : V.Domain) : Prop :=
  ∀ s, N.mem s u ↔ V.mem (e.map s) W

/-- The outside carrier E may contain additional points. The internal
carrier is required to contain precisely those shared by the two models. -/
def Support (d : N.Domain) (E : V.Domain) : Prop :=
  ∀ x, N.mem x d ↔ V.mem (e.map x) E

variable {d u : N.Domain} {E W : V.Domain}

theorem trace_subset (h : e.Trace u W) : V.MemberSubset (e.map u) W := by
  intro y hy
  obtain ⟨s, hs, rfl⟩ := e.preimage hy
  exact (h _).mp hs

theorem support_subset (h : e.Support d E) : V.MemberSubset (e.map d) E := by
  intro y hy
  obtain ⟨s, hs, rfl⟩ := e.preimage hy
  exact (h _).mp hs

theorem trace_restrict (hf : FilterZF.IsFilter_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W)
    {B : N.Domain} {Y : V.Domain} (hb : N.MemberSubset B d) (hy : V.mem Y W)
    (cover : ∀ x, N.mem x d → V.mem (e.map x) Y → N.mem x B) : N.mem B u := by
  obtain ⟨C, hc, hcd, hcy⟩ := hf.2.2.2 _ _ hd hy
  apply (ht _).mpr
  refine hf.2.2.1 C _ hc ?_ (fun x hx => e.support_subset hs x (e.subset hb _ hx))
  intro y h
  obtain ⟨x, hx, rfl⟩ := e.preimage (hcd y h)
  exact e.mem.mpr (cover _ hx (hcy _ h))

theorem trace_filter (hf : FilterZF.IsFilter_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W) :
    FilterZF.IsFilter_d (ℳ := N) d u := by
  have bounds : ∀ s, N.mem s u → N.MemberSubset s d :=
    fun s h x hx => (hs _).mpr (hf.1 (e.map s) ((ht _).mp h) (e.map x) (e.mem.mpr hx))
  refine ⟨bounds, (ht _).mpr hd, ?_, ?_⟩
  · intro s t h hst htd
    exact (ht _).mpr (hf.2.2.1 _ _ ((ht _).mp h) (e.subset hst)
      (fun x hx => e.support_subset hs x (e.subset htd _ hx)))
  · intro s t h h'
    obtain ⟨r, hr⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l e.inside)) s t
    obtain ⟨C, hc, hcs, hct⟩ := hf.2.2.2 _ _ ((ht _).mp h) ((ht _).mp h')
    have hrs : N.MemberSubset r s := fun x hx => ((hr x).mp hx).1
    have hrt : N.MemberSubset r t := fun x hx => ((hr x).mp hx).2
    refine ⟨r, e.trace_restrict hf hs ht hd (fun x hx => bounds _ h x (hrs x hx)) hc ?_, hrs, hrt⟩
    exact fun x _ hx => (hr x).mpr ⟨e.mem.mp (hcs _ hx), e.mem.mp (hct _ hx)⟩

theorem trace_proper (hp : FilterZF.Proper_d (ℳ := V) W) (ht : e.Trace u W) :
    FilterZF.Proper_d (ℳ := N) u := by
  intro s h
  obtain ⟨y, hy⟩ := hp _ ((ht _).mp h)
  obtain ⟨x, hx, _⟩ := e.preimage hy
  exact ⟨x, hx⟩

/-- Decide B in the ambient ultrafilter and restrict the negative answer
to the internal carrier; this gives maximality for all internal competitors. -/
theorem trace_maximal (h : FilterZF.Maximal_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W) :
    FilterZF.Maximal_d (ℳ := N) d u := by
  have zv := ZFC.models_zf_l e.outside
  have kv := ZF.modelsKP zv
  have kn := ZF.modelsKP (ZFC.models_zf_l e.inside)
  apply FilterZF.maximal_of_decides_d kn (e.trace_filter h.1 hs ht hd) (e.trace_proper h.2.1 ht)
  intro B C hB hC
  have hb : V.MemberSubset (e.map B) E :=
    fun x hx => e.support_subset hs _ (e.subset hB x hx)
  obtain ⟨P, hP⟩ := ZF.exists_powerSet zv E
  obtain ⟨Y, hy⟩ := KP.difference_exists_d kv (e.map B) E
  rcases FilterZF.maximal_decides_d kv hP h hb hy with h₁ | h₂
  · exact Or.inl ((ht _).mpr h₁)
  · right
    refine e.trace_restrict h.1 hs ht hd (fun x hx => ((hC x).mp hx).1) h₂ ?_
    intro x hx hxy
    exact (hC x).mpr ⟨hx, fun hxb => ((hy _).mp hxy).2 (e.mem.mpr hxb)⟩

theorem trace_fine {γ} (hf : FilterZF.IsFilter_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W)
    (fine : Fine (M := V) (e.map γ) E W) : Fine (M := N) γ d u := by
  have hZF := ZFC.models_zf_l e.inside
  intro a ha
  obtain ⟨Y, hy, hY⟩ := fine _ (e.mem.mpr ha)
  obtainₛ b, hb := ⟪x ∈ d | a ∈ x⟫
  refine ⟨b, e.trace_restrict hf hs ht hd (fun x hx => ((hb x).mp hx).1) hy ?_, hb⟩
  exact fun x hx hxy => (hb x).mpr ⟨hx, e.mem.mp (((hY _).mp hxy).2)⟩

/-- Pull back the pointwise intersection test. Its index may be a fixed
ordinal μ or the point x itself (the diagonal case). -/
theorem all_down {i f x} (ht : e.Trace u W)
    (h : Ed_all_d (M := V) (e.map i) W (e.map f) (e.map x)) :
    Ed_all_d (M := N) i u f x :=
  fun _ hj _ hs hjf => e.mem.mp (h _ (e.mem.mpr hj) _ ((ht _).mp hs) (e.entry hjf))

theorem trace_complete {κ} (hf : FilterZF.IsFilter_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W)
    (comp : Ed_complete_d (M := V) (e.map κ) E W) : Ed_complete_d (M := N) κ d u := by
  have hZF := ZFC.models_zf_l e.inside
  intro μ hμ F hF
  obtain ⟨Y, hy, hY⟩ := comp _ (e.mem.mpr hμ) _ (e.function_into hF (e.trace_subset ht))
  obtainₛ b, hb := ⟪x ∈ d | Ed_all_d(μ, u, F, x)⟫
  refine ⟨b, e.trace_restrict hf hs ht hd (fun x hx => ((hb x).mp hx).1) hy ?_, hb⟩
  exact fun x hx hxy => (hb x).mpr ⟨hx, e.all_down ht (((hY _).mp hxy).2)⟩

theorem trace_normal {γ} (hf : FilterZF.IsFilter_d (ℳ := V) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W)
    (norm : Normal (M := V) (e.map γ) E W) : Normal (M := N) γ d u := by
  have hZF := ZFC.models_zf_l e.inside
  intro F hF
  obtain ⟨Y, hy, hY⟩ := norm _ (e.function_into hF (e.trace_subset ht))
  obtainₛ b, hb := ⟪x ∈ d | Ed_all_d(x, u, F, x)⟫
  refine ⟨b, e.trace_restrict hf hs ht hd (fun x hx => ((hb x).mp hx).1) hy ?_, hb⟩
  exact fun x hx hxy => (hb x).mpr ⟨hx, e.all_down ht (((hY _).mp hxy).2)⟩

/-- All four properties hold for the *same* internal trace u. -/
theorem trace_measure {κ γ} (h : Measure (M := V) (e.map κ) (e.map γ) E W)
    (hs : e.Support d E) (ht : e.Trace u W) (hd : V.mem (e.map d) W) :
    Measure (M := N) κ γ d u :=
  ⟨e.trace_maximal h.1 hs ht hd, e.trace_fine h.1.1 hs ht hd h.2.1,
   e.trace_complete h.1.1 hs ht hd h.2.2.1, e.trace_normal h.1.1 hs ht hd h.2.2.2⟩

end Inclusion
end UltimateL.Intro
