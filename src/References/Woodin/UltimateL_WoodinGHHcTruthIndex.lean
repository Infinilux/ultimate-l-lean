import UltimateL_WoodinGHMoveCofinal
import UltimateL_WoodinGHMoveScheme
import UltimateL_WoodinGHMoveDecoder
import UltimateL_WoodinGHTemplateDerivation

/-! Certify the two canonical coordinate reals with one bounded
ordinal-square test. No internal well-order collapse axiom is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {w D H P p f g i j k n : M.Domain}
variable (hw : M.IsOmega w)
set_predicate GhHcIndex / ghHcIndex_m (w D f g) in M using K, Z.1 :=
  ⟪Fn0_d(w,w,f) ∧ Fn0_d(w,w,g) ∧ ∃ P ∈ D, ∃ H ∈ D, oc_square_sat_l(w,P,w,H) ∧
    ∀ k ∈ w, ∀ i ∈ w, ∀ j ∈ w, (rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g)) ↔
      ∃ p ∈ P, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,k,H)⟫

theorem gh_hc_index_delta {n} (w D f g : Term n) :
    (ghHcIndex_m w D f g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (oc_square_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
      (.iff (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
        (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))))))))

include hw in
theorem gh_hc_index_read (cert : GhHcIndex (M:=M) w D f g) : Kc_index_d J w f g := by
  obtain ⟨ff,gg,P,_,H,_,sq,read⟩ := cert
  refine ⟨ff,gg,fun k i j => ?_⟩
  constructor
  · rintro ⟨ki,kj⟩
    obtain ⟨kw,iw⟩ := ff.bound_l ki
    have jw := (gg.bound_l kj).2
    exact ⟨iw,jw,((sq.codes_l Z i j k).mpr ((read k kw i iw j jw).mp ⟨ki,kj⟩)).1⟩
  rintro ⟨iw,jw,pair⟩
  have kw := oc_pair_natural_l J Z hw iw jw pair
  exact (read k kw i iw j jw).mpr ((sq.codes_l Z i j k).mp ⟨pair,kw⟩)

theorem gh_hc_index_make (idx : Kc_index_d J w f g) (sq : Oc_square_d w P w H)
    (pd : M.mem P D) (hd : M.mem H D) : GhHcIndex (M:=M) w D f g := by
  refine ⟨idx.fst,idx.snd,P,pd,H,hd,sq,fun k kw i iw j jw => ?_⟩
  exact (idx.read k i j).trans ((and_iff_right iw).trans
    ((and_iff_right jw).trans ((and_iff_left kw).symm.trans (sq.codes_l Z i j k))))

#print axioms gh_hc_index_delta
#print axioms gh_hc_index_read
#print axioms gh_hc_index_make
end UltimateL.Intro.RankMarker
