import UltimateL_WoodinGHDescentColor
import UltimateL_WoodinGHMinimum

/-! The native Martin–Monk reduction closes the signed minimum
conditional on the existing Woodin 2.4(1) `UBClosure` interface.
The latter is a global statement for these arbitrary countable
grounds, not the ordinary-collapse trace closure from §4.9. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Category

/-- A native flip color lifts to a violation of universal Baireness
in the ambient ZFC. Only the common individual reals, digits, and
their graph entries are transported. -/
theorem gh_native_color_not_ground_ub {M V : Structure.{0}} (Z : M.Models ZF) (C : V.Models ZFC)
    (e : FullMap M V) {w R d Head : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (ground : Baire_d (pairs C) (e.map w) (e.map R))
    (dw : M.mem d w) (flips : GhNativeBitColor w R d Head) :
    ¬ UniversalBaire (M := V) (e.map w) (e.map R) (e.map Head) := by
  let D := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  obtain ⟨t,td,tw⟩ := real.1.1.2 d dw
  have ne : e.map d ≠ e.map t := fun h => KP.mem_irrefl_d K t (e.inj h ▸ td.predecessor_mem)
  apply gh_single_bit_color_not_ub C ground (e.mem.mpr dw) (e.mem.mpr tw)
  intro n' n'w x y r' s' flip a b
  obtain ⟨n,nw,rfl⟩ := (e.full w n').mp n'w
  have r'R := (ground.2 r').mpr (fn0_function_l (ZF.modelsKP D) a.1)
  have s'R := (ground.2 s').mpr (fn0_function_l (ZF.modelsKP D) b.1)
  obtain ⟨r,rr,rfl⟩ := (e.full R r').mp r'R
  obtain ⟨s,sr,rfl⟩ := (e.full R s').mp s'R
  have move (i v : M.Domain) :
      Rd_entry_d (M := M) i d v ↔ Rd_entry_d (M := V) (e.map i) (e.map d) (e.map v) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) D.1 i d v
  have same i (iw : M.mem i w) (distinct : i ≠ n) :
      Rd_entry_d (M := M) i d r ↔ Rd_entry_d (M := M) i d s := by
    rw [move i r,move i s,a.digit ne (e.mem.mpr iw),b.digit ne (e.mem.mpr iw)]
    have dif : e.map i ≠ e.map n := fun h => distinct (e.inj h)
    simpa [dif, Classical.not_not] using (flip (e.map i) (e.mem.mpr iw)).symm
  have split : Rd_entry_d (M := M) n d r ↔ ¬ Rd_entry_d (M := M) n d s := by
    rw [move n r,move n s,a.digit ne (e.mem.mpr nw),b.digit ne (e.mem.mpr nw)]
    exact ((not_congr (flip (e.map n) (e.mem.mpr nw))).trans (by simp [Classical.not_not])).symm
  exact e.mem.trans ((flips n nw r s rr sr same split).trans (not_congr e.mem.symm))

/-- Failure of native Wadge sequence well-foundedness produces an
actual native real subset that is not UB in the ground, under the
explicit AD input. No global UB-closure assumption is used to build it. -/
theorem gh_relative_descent_produces_non_ub {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    {ω R B S : V.Domain} (real : Baire_d (pairs C) ω R) (sub : V.MemberSubset B R)
    (ub : UniversalBaire (M := V) ω R B) (seed : Seed (M := V) B R S)
    (ad : WoodinAD) :
    let D := ZFC.models_zf_l C
    let Z := la_model_zf_l S D seed.transitive
    ∀ {w P Q}, Baire_d (kp_pair_l (ZF.modelsKP Z)) w (seed.real D) →
      InternalWadgeDescent Z w (seed.real D) P Q →
      ∃ Head, V.MemberSubset Head R ∧ La_d S Head ∧ ¬ UniversalBaire (M := V) ω R Head := by
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D seed.transitive
  let N := relativeModel D S
  let U := seed.real D
  let e : FullMap N V := ⟨Subtype.val,(la_inner_l D seed.transitive).inj,(la_inner_l D seed.transitive).full⟩
  change ∀ {w P Q : N.Domain}, Baire_d (kp_pair_l (ZF.modelsKP Z)) w U →
    InternalWadgeDescent Z w U P Q →
    ∃ Head, V.MemberSubset Head R ∧ La_d S Head ∧ ¬ UniversalBaire (M := V) ω R Head
  intro w P Q native chain
  have eq : ω = e.map w :=
    real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP D) native.1)
  have full : Baire_d (pairs C) (e.map w) (e.map U) := eq ▸ real
  have cc := gh_choice_of_full_reals Z C e native full
  have AD := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (ad V C count pc real sub ub seed)
  obtain ⟨d,_,dw⟩ := native.1.1.1
  obtain ⟨Head,small,flips⟩ := gh_actual_descent_color Z native AD cc chain (d := d)
  exact ⟨Head.val,(image_subset_iff_l e.map e.inj e.full).mpr small,Head.property,
    eq.symm ▸ gh_native_color_not_ground_ub Z C e native full dw flips⟩

theorem gh_relative_no_wadge_descent_of_ub_closure (closed : Remark44.UBClosure) :
    GhRelativeNoWadgeDescent := by
  intro V C count pc ω R B S real sub ub seed
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D seed.transitive
  change ∀ (w P : (relativeModel D S).Domain), Baire_d (kp_pair_l (ZF.modelsKP Z)) w (seed.real D) →
    (relativeModel D S).IsPowerSetOf P (seed.real D) → ∀ Q, ¬ InternalWadgeDescent Z w (seed.real D) P Q
  intro w P native _ Q chain
  obtain ⟨Head,hs,ha,bad⟩ := gh_relative_descent_produces_non_ub C count pc real sub ub seed
    (Remark44.ad_of_closure closed) native chain
  obtain ⟨Γ,good⟩ := topGamma_exists D ω R
  exact bad ((good Head).mp (closed V C count pc real good ((good B).mpr ⟨sub,ub⟩) seed Head hs ha)).2

/-- The existing GH signed ordinal machinery requires no separate
minimum axiom once Woodin 2.4(1) is supplied for these grounds. -/
theorem gh_ub_minimum_of_ub_closure (closed : Remark44.UBClosure) : GhUBMinimum :=
  (gh_ub_minimum_iff_relative_no_wadge_descent (Remark44.ad_of_closure closed)).mpr
    (gh_relative_no_wadge_descent_of_ub_closure closed)

/-- The current §2.7(1) chain accepts Woodin 2.4(1) in place of its
independent signed minimum input. The other three inputs remain. -/
theorem gh_coded_descent_of_ub_closure (closed : Remark44.UBClosure)
    (basis : GhCodeBasis) (sections : GhSectionTrees) (columns : GhColumnSystems) :
    CodedDescent :=
  gh_coded_descent (gh_ub_minimum_of_ub_closure closed) basis sections columns

#print axioms gh_coded_descent_of_ub_closure
#print axioms gh_native_color_not_ground_ub
#print axioms gh_relative_descent_produces_non_ub
#print axioms gh_relative_no_wadge_descent_of_ub_closure
#print axioms gh_ub_minimum_of_ub_closure
end UltimateL.Intro.RankMarker
