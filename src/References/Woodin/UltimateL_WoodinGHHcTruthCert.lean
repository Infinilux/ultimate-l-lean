import UltimateL_WoodinGHHcTruthIndex

/-! An ambient bounded test for two named HC arguments. The
predicate parameter A is kept separate from the set of all reals. -/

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
variable {T F a b w D R L q t f g h x z A n : M.Domain}
set_predicate GhHcName / ghHcName_m (w D z f g a x) in M using Z.1 :=
  ⟪∃ L ∈ D, ∃ T ∈ D, ∃ F ∈ D, kc_iso_sat_l(w,z,f,g,a,L,T,F,x)⟫

theorem gh_hc_name_delta {n} (w D z f g a x : Term n) :
    (ghHcName_m w D z f g a x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (kc_iso_delta_l ..)))

theorem gh_hc_name_read (h : GhHcName (M:=M) w D z f g a x) : Kh_name_d w z f g a x := by
  obtain ⟨L,_,T,_,F,_,ok⟩ := h
  exact ⟨L,T,F,ok⟩

variable (ψ : Rt_form_m 4)
attribute [local simp] ghRTFour_m_freeClosed

set_option maxHeartbeats 2100000 in
set_predicate GhHcCert / ghHcCert_m (w R A D x q) in M using K, Z.1, ψ :=
  ⟪x ∈ R ∧ ∃ z ∈ w, (∀ t ∈ z, t ∉ z) ∧
    ∃ f ∈ R, ∃ g ∈ R, ∃ a ∈ R, ∃ b ∈ R, GhHcIndex(w,D,f,g) ∧
      GhHcName(w,D,z,f,g,a,x) ∧ GhHcName(w,D,z,f,g,b,q) ∧ ghRTFour_sat_l(A,R,f,g,a,b)⟫

theorem gh_hc_cert_delta {n} (w R A D x q : Term n) :
    (ghHcCert_m ψ w R A D x q).IsDelta0 :=
  .conj (.mem _ _) (.existsMem _ (.conj (.forallMem _ (.neg (.mem _ _)))
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (gh_hc_index_delta ..) (.conj (gh_hc_name_delta ..)
        (.conj (gh_hc_name_delta ..) (rt_lower_delta_l ..))))))))))

#print axioms gh_hc_name_delta
#print axioms gh_hc_name_read
#print axioms gh_hc_cert_delta
end UltimateL.Intro.RankMarker
