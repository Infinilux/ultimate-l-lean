import UltimateL_WoodinGHVoteSlices
import UltimateL_WoodinGHStableSequence

/-! For the finitely many tests used by a real formula, a choice
on a measure-one set suffices. Countable completeness stabilizes all
digits of a chosen real, so the witness becomes constant. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhSliceChoice (U R G f : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∀ {n} (p : Rt_form_m (n+1)), (⟨n,p⟩ : GhRealQuery) ∈ qs →
    ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) R) →
    GhSliceLarge (M := M) U R G f (fun Y => ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) →
    ∃ A h, M.mem A U ∧ M.IsSetFunction J h ∧ ∀ d, M.mem d A →
      ∃ y, Rd_entry_d d y h ∧ M.mem y R ∧ ∀ Y, GhWordSlice (M := M) R G f d Y →
        Rt_truth_d Y R p (Fin.cases y v)

variable (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))

include real dc u cc in
theorem gh_slice_pick_of_selector {n} (p : Rt_form_m (n+1)) (v : Fin n → M.Domain)
    (sel : ∃ A h, M.mem A U ∧ M.IsSetFunction J h ∧ ∀ d, M.mem d A →
      ∃ y, Rd_entry_d d y h ∧ M.mem y R ∧ ∀ Y, GhWordSlice (M := M) R G f d Y →
        Rt_truth_d Y R p (Fin.cases y v)) :
    ∃ y, M.mem y R ∧ GhSliceLarge (M := M) U R G f (fun Y => Rt_truth_d Y R p (Fin.cases y v)) := by
  obtain ⟨A,h,au,fn,read⟩ := sel
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨B,y,bu,ba,same⟩ := gh_stable_sequence Z real.1 dc u cc au pool (F := h) (by
    intro d da
    obtain ⟨z,dz,zr,_⟩ := read d da
    exact ⟨z,dz,fn0_of_function_l K ((real.2 z).mp zr)⟩) fn.2
  obtain ⟨d,db⟩ := u.2.1 B bu
  obtain ⟨z,dz,zr,_⟩ := read d (ba d db)
  obtain rfl := fn.2 d y z (same d db) dz
  refine ⟨y,zr,B,bu,?_⟩
  intro a Y ab sl
  obtain ⟨t,at',_,yes⟩ := read a (ba a ab)
  obtain rfl := fn.2 a y t (same a ab) at'
  exact yes Y sl

include real dc u cc in
theorem gh_slice_pick {qs : List GhRealQuery} (choice : GhSliceChoice Z U R G f qs)
    {n} (p : Rt_form_m (n+1)) (hp : (⟨n,p⟩ : GhRealQuery) ∈ qs)
    (v : Fin n → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (ne : GhSliceLarge (M := M) U R G f (fun Y => ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v))) :
    ∃ y, M.mem y R ∧ GhSliceLarge (M := M) U R G f (fun Y => Rt_truth_d Y R p (Fin.cases y v)) := by
  exact gh_slice_pick_of_selector Z real dc u cc p v (choice p hp v vr ne)

include Z map red in
theorem gh_slice_atom (xr : M.mem x R) :
    M.mem x E ↔ GhSliceLarge (M := M) U R G f (fun Y => M.mem x Y) := by
  obtain ⟨y,yr,xy⟩ := map.1.2.1 x xr
  rw [red x xr y yr xy]
  constructor
  · rintro ⟨A,au,all⟩
    refine ⟨A,au,?_⟩
    intro d Y da sl
    obtain ⟨B,yb,db⟩ := all d da
    exact (sl x).mpr ⟨xr,y,B,xy,yb,db⟩
  rintro ⟨A,au,all⟩
  refine ⟨A,au,?_⟩
  intro d da
  obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
  obtain ⟨_,z,B,xz,zb,db⟩ := (sl x).mp (all d Y da sl)
  obtain rfl := (fn0_function_l K map.1).1.2 x y z xy xz
  exact ⟨B,zb,db⟩

#print axioms gh_slice_pick_of_selector
#print axioms gh_slice_pick
#print axioms gh_slice_atom
end UltimateL.Intro.RankMarker
