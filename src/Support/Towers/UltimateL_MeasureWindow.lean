import UltimateL_MeasureClub
import UltimateL_PrelimDefinable

/-!
# Measurability in limit ranks

Rank windows in the argument need not themselves satisfy replacement.
All arbitrary subsets, filter extensions and short function graphs used
below lie in the same window, by the limit-height hypothesis.
-/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim
universe u
variable {M : Structure.{u}} {θ A μ U : M.Domain} (z : M.Models ZF)
local notation "K" => ZF.modelsKP z
local notation "I" => kp_pair_l (ZF.modelsKP z)

set_predicate HasMeasure / hasMeasure_m (μ U) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(μ) ∧ FilterZF.maximal_sat_d(μ,U) ∧
    ed_nonprincipal_sat_l(U) ∧ ed_complete_sat_l(μ,μ,U)⟫

theorem has_measure : HasMeasure (M := M) μ U ↔ Measure M μ U :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.ord,h.ultra,h.nonprincipal,h.complete⟩⟩

structure Window (M : Structure.{u}) (A : M.Domain) : Prop where
  transitive : M.TransitiveSet A
  subset : ∀ {x y}, M.mem x A → M.MemberSubset y x → M.mem y A
  power : ∀ {x p}, M.mem x A → M.IsPowerSetOf p x → M.mem p A
  joint : ∀ {x y}, M.mem x A → M.mem y A → ∃ b, M.mem b A ∧ M.MemberSubset x b ∧ M.MemberSubset y b

theorem rank_window (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ) : Window M A :=
  ⟨v_transitive_l I rank,fun h s => v_subset_mem_l I rank h s,
    fun h p => v_power_mem_l I rank lim h p,fun h k => v_joint_bound_l I rank h k⟩

variable (w : Window M A) (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "tr" => Window.transitive w

include w in
theorem subset_iff (a b : (N).Domain) :
    (N).MemberSubset a b ↔ M.MemberSubset a.val b.val :=
  ⟨fun p t ta => p (⟨t,tr _ a.property _ ta⟩ : (N).Domain) ta,fun p t ta => p t.val ta⟩

include w in
theorem filter_iff (m u : (N).Domain) :
    FilterZF.IsFilter_d (ℳ := N) m u ↔ FilterZF.IsFilter_d (ℳ := M) m.val u.val := by
  have sub := subset_iff w ne
  constructor
  · intro p
    refine ⟨fun s su => (sub _ _).mp (p.1 (⟨s,tr _ u.property _ su⟩ : (N).Domain) su),p.2.1,?_,?_⟩
    · intro s t su st tm
      let a := (⟨s,tr _ u.property _ su⟩ : (N).Domain)
      let b := (⟨t,w.subset m.property tm⟩ : (N).Domain)
      exact p.2.2.1 a b su ((sub a b).mpr st) ((sub b m).mpr tm)
    · intro s t su tu
      obtain ⟨r,ru,rs,rt⟩ := p.2.2.2 (⟨s,tr _ u.property _ su⟩ : (N).Domain) (⟨t,tr _ u.property _ tu⟩ : (N).Domain) su tu
      exact ⟨r.val,ru,(sub r (⟨s,tr _ u.property _ su⟩ : (N).Domain)).mp rs,(sub r (⟨t,tr _ u.property _ tu⟩ : (N).Domain)).mp rt⟩
  · intro p
    refine ⟨fun s su => (sub s m).mpr (p.1 s.val su),p.2.1,?_,?_⟩
    · intro s t su st tm
      exact p.2.2.1 s.val t.val su ((sub s t).mp st) ((sub t m).mp tm)
    · intro s t su tu
      obtain ⟨r,ru,rs,rt⟩ := p.2.2.2 s.val t.val su tu
      exact ⟨(⟨r,tr _ u.property _ ru⟩ : (N).Domain),ru,(sub _ s).mpr rs,(sub _ t).mpr rt⟩

include w in
theorem proper_iff (u : (N).Domain) :
    FilterZF.Proper_d (ℳ := N) u ↔ FilterZF.Proper_d (ℳ := M) u.val := by
  constructor
  · intro p s su
    obtain ⟨x,xs⟩ := p (⟨s,tr _ u.property _ su⟩ : (N).Domain) su
    exact ⟨x.val,xs⟩
  · intro p s su
    obtain ⟨x,xs⟩ := p s.val su
    exact ⟨(⟨x,tr _ s.property _ xs⟩ : (N).Domain),xs⟩

include z w in
theorem filter_mem {μ U : M.Domain} (ma : M.mem μ A)
    (h : FilterZF.IsFilter_d (ℳ := M) μ U) : M.mem U A := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet z μ
  exact w.subset (w.power ma pow)
    (fun x xu => (pow x).mpr (h.1 x xu))

include z w in
theorem maximal_iff (m u : (N).Domain) :
    FilterZF.Maximal_d (ℳ := N) m u ↔ FilterZF.Maximal_d (ℳ := M) m.val u.val := by
  constructor
  · intro p
    refine ⟨(filter_iff w ne m u).mp p.1,(proper_iff w ne u).mp p.2.1,?_⟩
    intro g fil pro ug
    let t := (⟨g,filter_mem z w m.property fil⟩ : (N).Domain)
    exact (subset_iff w ne t u).mp (p.2.2 t ((filter_iff w ne m t).mpr fil)
      ((proper_iff w ne t).mpr pro) ((subset_iff w ne u t).mpr ug))
  · intro p
    refine ⟨(filter_iff w ne m u).mpr p.1,(proper_iff w ne u).mpr p.2.1,?_⟩
    intro g fil pro ug
    exact (subset_iff w ne g u).mpr (p.2.2 g.val ((filter_iff w ne m g).mp fil)
      ((proper_iff w ne g).mp pro) ((subset_iff w ne u g).mp ug))

include z w in
theorem fn_mem {x y f : M.Domain} (xa : M.mem x A) (ya : M.mem y A)
    (h : Fn0_d x y f) : M.mem f A := by
  obtain ⟨b,ba,xb,yb⟩ := w.joint xa ya
  obtain ⟨P,hp⟩ := ZF.exists_powerSet z b
  obtain ⟨Q,hq⟩ := ZF.exists_powerSet z P
  refine w.subset (w.power (w.power ba hp) hq) ?_
  intro p pf
  obtain ⟨i,ix,j,jy,s,t,ss,tt,pp⟩ := h.1 p pf
  refine (hq p).mpr (fun v vp => (hp v).mpr ?_)
  intro r rv
  rcases (pp v).mp vp with rfl|rfl
  · exact ((ss r).mp rv).symm ▸ xb i ix
  · rcases (tt r).mp rv with rfl|rfl
    · exact xb _ ix
    · exact yb _ jy

include w in
theorem nonprincipal_iff (u : (N).Domain) :
    Ed_nonprincipal_d (M := N) u ↔ Ed_nonprincipal_d (M := M) u.val := by
  constructor
  · intro h x s one su
    let b : (N).Domain := ⟨s,tr _ u.property _ su⟩
    let a : (N).Domain := ⟨x,tr _ b.property _ ((one x).mpr rfl)⟩
    exact h a b (fun y => (one y.val).trans
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩) su
  · intro h x s one su
    refine h x.val s.val (fun y => ⟨fun ys => ?_,fun eq => ?_⟩) su
    · let a : (N).Domain := ⟨y,tr _ s.property _ ys⟩
      exact congrArg Subtype.val ((one a).mp ys)
    · subst y
      exact (one x).mpr rfl

include z w in
theorem all_iff (m u f x : (N).Domain) :
    Ed_all_d (M := N) m u f x ↔ Ed_all_d (M := M) m.val u.val f.val x.val := by
  constructor
  · intro h i im s su g
    let a : (N).Domain := ⟨i,tr _ m.property _ im⟩
    let b : (N).Domain := ⟨s,tr _ u.property _ su⟩
    exact h a im b su ((rt_entry_l tr ne z.1 a b f).mpr g)
  · intro h i im s su g
    exact h i.val im s.val su ((rt_entry_l tr ne z.1 i s f).mp g)

include z w in
theorem complete_iff (m u : (N).Domain) :
    Ed_complete_d (M := N) m m u ↔ Ed_complete_d (M := M) m.val m.val u.val := by
  constructor
  · intro h i im f fn
    let a : (N).Domain := ⟨i,tr _ m.property _ im⟩
    let b : (N).Domain := ⟨f,fn_mem z w a.property u.property fn⟩
    obtain ⟨r,ru,read⟩ := h a im b ((rt_fn_l tr ne z.1 a u b).mpr fn)
    refine ⟨r.val,ru,fun x => ⟨fun xr => ?_,fun hy => ?_⟩⟩
    · let y : (N).Domain := ⟨x,tr _ r.property _ xr⟩
      obtain ⟨ym,hx⟩ := (read y).mp xr
      exact ⟨ym,(all_iff z w ne a u b y).mp hx⟩
    · let y : (N).Domain := ⟨x,tr _ m.property _ hy.1⟩
      exact (read y).mpr ⟨hy.1,(all_iff z w ne a u b y).mpr hy.2⟩
  · intro h i im f fn
    obtain ⟨r,ru,read⟩ := h i.val im f.val ((rt_fn_l tr ne z.1 i u f).mp fn)
    refine ⟨⟨r,tr _ u.property _ ru⟩,ru,fun x => ?_⟩
    exact (read x.val).trans (and_congr_right fun _ => (all_iff z w ne i u f x).symm)

include z w in
theorem measure_iff (m u : (N).Domain) :
    Measure N m u ↔ Measure M m.val u.val := by
  rw [← has_measure,← has_measure]
  exact and_congr (rt_ordinal_iff_l tr ne K m) (and_congr (maximal_iff z w ne m u)
    (and_congr (nonprincipal_iff w ne u) (complete_iff z w ne m u)))

end UltimateL.MeasureStep
