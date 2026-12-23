import UltimateL_WoodinGHClubBasis

/-! A finite transitive range is encoded by a word of row indices. Each
row is itself a word, with a distinguished digit for membership. The
last position names the point. All readings have bounded quantifiers. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

set_predicate GhHfRow / ghHfRow_m (T E B o l h y p) in M :=
  ⟪∃ t ∈ T, rd_entry0_sat_l(t,p,E) ∧
    ∀ j ∈ l, ∀ z ∈ B, rd_entry0_sat_l(j,z,h) → (z ∈ y ↔ rd_entry0_sat_l(j,o,t))⟫

theorem gh_hf_row_delta {a} (T E B o l h y p : Term a) :
    (ghHfRow_m T E B o l h y p).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.iff (.mem _ _) (rd_entry0_delta_l ..))))))

set_predicate GhHfRun / ghHfRun_m (w T E B o s l h) in M :=
  ⟪Fn0_d(l,w,s) ∧ Fn0_d(l,B,h) ∧
    ∀ i ∈ l, ∀ y ∈ B, rd_entry0_sat_l(i,y,h) →
      (∀ z ∈ y, ∃ j ∈ l, rd_entry0_sat_l(j,z,h)) ∧
      ∀ p ∈ w, rd_entry0_sat_l(i,p,s) → GhHfRow(T,E,B,o,l,h,y,p)⟫

theorem gh_hf_run_delta {a} (w T E B o s l h : Term a) :
    (ghHfRun_m w T E B o s l h).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
        (.forallMem _ (.imp (rd_entry0_delta_l ..) (gh_hf_row_delta ..))))))))

set_predicate GhHfLabel / ghHfLabel_m (w T E B o x k) in M :=
  ⟪∃ s ∈ T, rd_entry0_sat_l(s,k,E) ∧ ∃ l ∈ w, ∃ h ∈ B,
    GhHfRun(w,T,E,B,o,s,l,h) ∧
    ∃ i ∈ l, (∀ j ∈ l, i ∉ j) ∧ rd_entry0_sat_l(i,x,h)⟫

theorem gh_hf_label_delta {a} (w T E B o x k : Term a) :
    (ghHfLabel_m w T E B o x k).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (gh_hf_run_delta ..) (.existsMem _
      (.conj (.forallMem _ (.neg (.mem _ _))) (rd_entry0_delta_l ..)))))))

set_predicate GhHfMark / ghHfMark_m (w T E B o r x) in M :=
  ⟪∃ k ∈ w, rd_entry0_sat_l(k,o,r) ∧ GhHfLabel(w,T,E,B,o,x,k)⟫

theorem gh_hf_mark_delta {a} (w T E B o r x : Term a) :
    (ghHfMark_m w T E B o r x).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (gh_hf_label_delta ..))

#print axioms gh_hf_row_delta
#print axioms gh_hf_run_delta
#print axioms gh_hf_label_delta
#print axioms gh_hf_mark_delta
end UltimateL.Intro.RankMarker
