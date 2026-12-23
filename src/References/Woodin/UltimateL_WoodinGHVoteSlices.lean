import UltimateL_WoodinGHVoteCofinal
import UltimateL_WoodinGHFiniteReal

/-! Evaluate a chart at one word at a time, after a continuous
substitution. All slices and sets of successful indices are internal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

set_predicate GhWordSlice / ghWordSlice_m (R G f d Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ R ∧ ∃ y B, rd_entry0_sat_l(x,y,f) ∧
    rd_entry0_sat_l(y,B,G) ∧ d ∈ B⟫

include Z in
theorem gh_word_slice (R G f d : M.Domain) :
    ∃ Y, GhWordSlice (M := M) R G f d Y := by
  obtainₛ Y,read := ⟪x ∈ R | ∃ y B, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,B,G) ∧ d ∈ B⟫
  exact ⟨Y,read⟩

include Z in
theorem gh_word_slice_unique {d : M.Domain}
    (a : GhWordSlice (M := M) R G f d A) (b : GhWordSlice (M := M) R G f d B) : A = B :=
  Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm

def GhSliceLarge (U R G f : M.Domain) (p : M.Domain → Prop) : Prop :=
  ∃ A, M.mem A U ∧ ∀ d Y, M.mem d A → GhWordSlice (M := M) R G f d Y → p Y

variable (u : Maximal_d (ℳ := M) X U) {p q : M.Domain → Prop}

theorem gh_slice_mono (large : GhSliceLarge (M := M) U R G f p)
    (imp : ∀ Y, p Y → q Y) : GhSliceLarge (M := M) U R G f q := by
  obtain ⟨A,au,good⟩ := large
  exact ⟨A,au,fun d Y da sl => imp Y (good d Y da sl)⟩

include u in
theorem gh_slice_and :
    GhSliceLarge (M := M) U R G f (fun Y => p Y ∧ q Y) ↔
    GhSliceLarge (M := M) U R G f p ∧ GhSliceLarge (M := M) U R G f q := by
  refine ⟨fun h => ⟨gh_slice_mono h (fun _ => And.left),gh_slice_mono h (fun _ => And.right)⟩,?_⟩
  rintro ⟨⟨A,au,left⟩,⟨B,bu,right⟩⟩
  obtain ⟨C,cu,ca,cb⟩ := u.1.2.2.2 A B au bu
  exact ⟨C,cu,fun d Y dc' sl => ⟨left d Y (ca d dc') sl,right d Y (cb d dc') sl⟩⟩

include Z u in
theorem gh_slice_witness (large : GhSliceLarge (M := M) U R G f p) :
    ∃ d Y, M.mem d X ∧ GhWordSlice (M := M) R G f d Y ∧ p Y := by
  obtain ⟨A,au,good⟩ := large
  obtain ⟨d,da⟩ := u.2.1 A au
  obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
  exact ⟨d,Y,u.1.1 A au d da,sl,good d Y da sl⟩

include Z u in
theorem gh_slice_const (a : Prop) :
    GhSliceLarge (M := M) U R G f (fun _ => a) ↔ a :=
  ⟨fun h => by obtain ⟨_,_,_,_,yes⟩ := gh_slice_witness Z u h; exact yes,
    fun yes => ⟨X,u.1.2.1,fun _ _ _ _ => yes⟩⟩

private noncomputable def sliceSchema {k} (p : Rt_form_m k) : UnarySchema (k+1) :=
  ⟨closedₛ[rt_lower_closed_l p .newest (.bound 1)
    (fun i => .bound i.succ.succ) rfl rfl (fun _ => rfl)]
    rt_lower_m p .newest (.bound 1) (fun i => .bound i.succ.succ)⟩

include Z u in
set_option maxHeartbeats 1200000 in
theorem gh_slice_neg {k} (φ : Rt_form_m k) (v : Fin k → M.Domain) :
    GhSliceLarge (M := M) U R G f (fun Y => ¬ Rt_truth_d Y R φ v) ↔
    ¬ GhSliceLarge (M := M) U R G f (fun Y => Rt_truth_d Y R φ v) := by
  constructor
  · intro neg pos
    obtain ⟨_,_,_,_,no,yes⟩ := gh_slice_witness Z u ((gh_slice_and u).mpr ⟨neg,pos⟩)
    exact no yes
  intro no
  obtainₛ T,pow := ⟪𝒫(R)⟫
  let ρ : Env M (k+1) := ⟨Fin.cases R v,fun _ => R⟩
  obtain ⟨H,read⟩ := ZF.separates_l Z (sliceSchema φ) ρ T
  have truth Y : M.mem Y H ↔ M.MemberSubset Y R ∧ Rt_truth_d Y R φ v := by
    refine (read Y).trans (and_congr (pow Y) ?_)
    simp only [sliceSchema,schema_eval,rt_lower_sat_l Z.1]
    exact Iff.of_eq (congrArg (Rt_truth_d Y R φ) (funext fun _ => rfl))
  obtainₛ A,test := ⟪d ∈ X | ∃ Y ∈ H, GhWordSlice(R,G,f,d,Y)⟫
  obtainₛ B,cut := ⟪d ∈ X | d ∉ A⟫
  obtainₛ W,px := ⟪𝒫(X)⟫
  have bu := (maximal_decides_d K px u
    (show M.MemberSubset A X from fun d da => ((test d).mp da).1) cut).resolve_left (by
      intro au
      apply no
      refine ⟨A,au,?_⟩
      intro d Y da sl
      obtain ⟨_,Y',yh,s⟩ := (test d).mp da
      obtain rfl := gh_word_slice_unique Z sl s
      exact ((truth _).mp yh).2)
  refine ⟨B,bu,?_⟩
  intro d Y db sl yes
  obtain ⟨dx,bad⟩ := (cut d).mp db
  exact bad ((test d).mpr ⟨dx,Y,(truth Y).mpr ⟨fun x xy => ((sl x).mp xy).1,yes⟩,sl⟩)

#print axioms gh_word_slice
#print axioms gh_word_slice_unique
#print axioms gh_slice_mono
#print axioms gh_slice_and
#print axioms gh_slice_witness
#print axioms gh_slice_const
#print axioms gh_slice_neg
end UltimateL.Intro.RankMarker
