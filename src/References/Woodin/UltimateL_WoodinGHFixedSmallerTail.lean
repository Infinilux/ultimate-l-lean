import UltimateL_WoodinGHFixedRealCondensation
import UltimateL_WoodinGHFixedUniformInnerTheta
import UltimateL_WoodinGHOrdinalCut
import UltimateL_WoodinGHNestedSublevel

/-!
Uniform stabilization of all real sets on the smaller-seed Jensen tails.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β η Y₁ W₀ I f g z : M.Domain}

variable {c h L : M.Domain} (real : Baire_d J w R) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R T)
include real br in
set_option maxHeartbeats 450000 in
theorem gh_fixed_relative_real_before (c : (relativeModel Z T).Domain)
    (cr : M.MemberSubset c.val R) (j : (relativeModel Z T).Domain)
    (th : Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z t.transitive))) (t.real Z) j) :
    ∃ δ Y, M.mem δ j.val ∧ Ja_d (M:=M) T δ Y ∧ M.mem c.val Y := by
  let L := relativeModel Z T
  let W := la_model_zf_l T Z t.transitive
  let u := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,u.inj,u.full⟩
  let r := t.real Z
  let a : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,low⟩ := Wadge.reflect_reals Z W u (r:=r) real
  obtain ⟨s,ss⟩ := seed_exists W a r
  have es : s.val = T := (ss.image Z W u).unique Z t
  have all : ∀ z : L.Domain, La_d s z := by
    have eq : s = (⟨T,la_seed_l T P₀⟩ : L.Domain) := Subtype.ext es
    rw [eq]
    exact la_model_all_l Z t.transitive
  have ar : L.MemberSubset a r := fun y hy => br y.val hy
  have cc : L.MemberSubset c r := fun y hy => cr y.val hy
  obtain ⟨δ,Y,dj,lev,_,cy,_⟩ := gh_fixed_real_condensation W low th ar ss all cc
    .falsum (by simp only [Definitional.Formula.FreeClosed])
  have oj : M.IsOrdinal (e.map δ) := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp lev.1
  have up : Relative.Ja_value_d (e.map s) (e.map δ) (e.map Y) :=
    @ja_value_image_l L M e.map e.inj e.full s δ Y lev.2
  have eq : e.map s = T := es
  rw [eq] at up
  exact ⟨e.map δ,e.map Y,e.mem.mpr dj,⟨oj,up⟩,e.mem.mpr cy⟩

include real br in
theorem gh_fixed_relative_real_complete (j : (relativeModel Z T).Domain)
    (th : Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z t.transitive))) (t.real Z) j)
    (bound : M.MemberSubset j.val b) (jt : Ja_d (M:=M) T b Y) :
    ∀ C, M.MemberSubset C R → (M.mem C Y ↔ La_d T C) := by
  intro C cr
  refine ⟨fun cy => ⟨b,Y,jt,cy⟩,fun z => ?_⟩
  obtain ⟨δ,D,dj,lev,cd⟩ := gh_fixed_relative_real_before Z real br t ⟨C,z⟩ cr j th
  exact ja_mono_l T P₀ (jt.1.transitive _ (bound _ dj)) lev.2 jt.2 _ cd

variable (ad : AD_d J) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
include real ad ar seed lev ready in
set_option maxHeartbeats 1600000 in
theorem gh_fixed_cut_inner_theta (xr : M.mem x R)
    (frame : GhCutFrame Z U w q x α X E) (high : ¬ M.SuccessorOf α w) :
    ∃ b, M.mem b β ∧ ∀ {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
      {v r j : N.Domain}, Baire_d (kp_pair_l (ZF.modelsKP W)) v r → e.map r = R →
      (∀ D, e.map D ≠ A) → Theta (kp_pair_l (ZF.modelsKP W)) r j → M.MemberSubset (e.map j) b := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨b,bb,bd⟩ := gh_cut_frame_ordinal_bound Z real idx ar seed lev su ready xr frame high
  refine ⟨b,bb,?_⟩
  intro N W e v r j low same out th
  subst R
  have vw := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full low.1 real.1
  have up : Baire_d J (e.map v) (e.map r) := vw.symm ▸ real
  exact gh_fixed_smaller_theta Z W e up low ad ar out seed
    (ja_transitive_l S P₀ seed.transitive lev.2) su ready th (lev.1.mem bb) bd

include real ad ar seed lev ready in
set_option maxHeartbeats 2200000 in
/-- Every omitted-generator universe has a stable real powerset on the
same tail. Its representing stage is an actual member of the original
carrier. There is no limit restriction on the ordinal in the decoder. -/
theorem gh_fixed_cut_real_tail (xr : M.mem x R)
    (frame : GhCutFrame Z U w q x α X E) (high : ¬ M.SuccessorOf α w) :
    ∃ b, M.mem b β ∧ ∀ B T, M.MemberSubset B R → Seed (M:=M) B R T → ¬ La_d T A →
      M.mem T U ∧ ∀ a, M.MemberSubset b a → M.mem a β →
      ∃ Y, M.mem Y U ∧ Ja_d (M:=M) T a Y ∧
        ∀ C, M.MemberSubset C R → (M.mem C Y ↔ La_d T C) := by
  obtain ⟨b,bb,bd⟩ := gh_fixed_cut_inner_theta Z real ad ar seed lev su ready xr frame high
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su
    (fun i ib => ((ht i).mp ib).1) ready.2.1
  refine ⟨b,bb,?_⟩
  intro B T br t out
  let N := relativeModel Z T
  let W := la_model_zf_l T Z t.transitive
  let inner := la_inner_l Z t.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  let r := t.real Z
  let c : N.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,low⟩ := Wadge.reflect_reals Z W inner (r:=r) real
  have vw := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full low.1 real.1
  have up : Baire_d J (e.map v) (e.map r) := vw.symm ▸ real
  have miss : ∀ D, e.map D ≠ A := by
    intro D h
    apply out
    rw [←h]
    exact D.property
  have sub : N.MemberSubset c r := fun y hy => br y.val hy
  have bu : M.mem B U := gh_fixed_smaller_real_set Z W e up low ad ar miss seed tu su ready sub
  obtain ⟨V,jv⟩ := ja_value_exists_l T P₀ β
  obtain ⟨vu,tv,_⟩ := gh_nested_real_seed Z real seed lev su ready br bu t (Y:=V) ⟨lev.1,jv⟩
  have tv' := vu T tv
  obtain ⟨j,th⟩ := theta_exists W r
  have bound := bd W e low rfl miss th
  refine ⟨tv',?_⟩
  intro a ba ab
  obtain ⟨Y,yu,jy⟩ := cross T tv' a ab
  have jt : Ja_d (M:=M) T a Y := ⟨lev.1.mem ab,jy⟩
  exact ⟨Y,yu,jt,gh_fixed_relative_real_complete Z real br t j th (fun i h => ba i (bound i h)) jt⟩

#print axioms gh_fixed_relative_real_complete
#print axioms gh_fixed_cut_real_tail

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
