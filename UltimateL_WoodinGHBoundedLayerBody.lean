import UltimateL_WoodinGHBoundedLayerLow

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


set_option maxHeartbeats 1600000 in
set_predicate GhLayerCore / ghLayerCore_m (w R x q j L P η H S A F W) in M using K, Z.1 :=
  ⟪w ∈ j ∧ q ∈ η ∧ q ∈ L ∧ x ∈ L ∧ R ∈ L ∧
    (∀ u ∈ S, u ⊆ S) ∧ KP.ord0_sat_l(j) ∧ (∀ u ∈ j, ∃ v ∈ j, u ∈ v) ∧
    ja_cert_sat_l(S,A,F,W) ∧ j ∈ A ∧ rd_entry0_sat_l(j,L,F) ∧
    GhLayerIndex(w,R,L,P,η,H)⟫

theorem gh_layer_core_delta {n} (w R x q j L P η H S A F W : Term n) :
    (ghLayerCore_m w R x q j L P η H S A F W).IsDelta0 := by
  refine .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) ?_))))
  refine .conj (.forallMem _ (.atom ..)) (.conj (KP.ord0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (.mem ..))) ?_))
  exact .conj (ja_cert_delta_l ..) (.conj (.mem ..)
    (.conj (rd_entry0_delta_l ..) (gh_layer_index_delta ..)))

include Z in
theorem gh_layer_core_extract (core : GhLayerCore (M:=M) w R x q j L P η H S A F W) :
    M.mem w j ∧ M.mem q η ∧ M.mem q L ∧ M.mem x L ∧ M.mem R L ∧
    M.TransitiveSet S ∧ M.IsLimitOrdinal j ∧ Ja_d S j L ∧
    GhLayerIndex (M:=M) w R L P η H := by
  obtain ⟨wj,qe,ql,xl,rl,tr,oj,li,cert,_,entry,idx⟩ := core
  exact ⟨wj,qe,ql,xl,rl,tr,⟨oj,⟨w,wj⟩,li⟩,
    ⟨oj,(rc_value_sat_l Z.1 ja_op_s (ja_env_l S) j L).mpr (cert.value_l entry)⟩,idx⟩

/-- Fixed bounded syntax for the *entire* certificate. It does not
require a satisfaction predicate at the outer carrier. -/
noncomputable def ghLayerBody_m {n} (w R x q j L P η H S A F W : Term n) : Formula 1 n :=
  .conj (ghLayerCore_m w R x q j L P η H S A F W) (ghLayerLowDecode_m w L q x)

theorem gh_layer_body_delta {n} (w R x q j L P η H S A F W : Term n) :
    (ghLayerBody_m w R x q j L P η H S A F W).IsDelta0 :=
  .conj (gh_layer_core_delta ..) (gh_layer_low_decode_delta ..)

theorem gh_layer_body_closed {n} (w R x q j L P η H S A F W : Term n)
    (cw : w.freeSupport = []) (cr : R.freeSupport = []) (cx : x.freeSupport = [])
    (cq : q.freeSupport = []) (cj : j.freeSupport = []) (cl : L.freeSupport = [])
    (cp : P.freeSupport = []) (ce : η.freeSupport = []) (ch : H.freeSupport = [])
    (cs : S.freeSupport = []) (ca : A.freeSupport = []) (cf : F.freeSupport = [])
    (cu : W.freeSupport = []) : (ghLayerBody_m w R x q j L P η H S A F W).FreeClosed :=
  ⟨ghLayerCore_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ cw cr cx cq cj cl cp ce ch cs ca cf cu,
    gh_layer_low_decode_closed _ _ _ _ cw cl cq cx⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_layer_body_read {n} (ρ : Env M n) (w R x q j L P η H S A F W : Term n)
    (hw : M.IsOmega (w.eval ρ)) :
    Formula.satisfies ρ (ghLayerBody_m w R x q j L P η H S A F W) ↔
    GhLayerCore (M:=M) (w.eval ρ) (R.eval ρ) (x.eval ρ) (q.eval ρ) (j.eval ρ) (L.eval ρ) (P.eval ρ)
      (η.eval ρ) (H.eval ρ) (S.eval ρ) (A.eval ρ) (F.eval ρ) (W.eval ρ) ∧
    GhLayerLowDecode Z (L.eval ρ) (w.eval ρ) (q.eval ρ) (x.eval ρ) := by
  rw [ghLayerBody_m,Formula.satisfies_conj_iff,ghLayerCore_sat_l Z]
  apply and_congr_right
  intro core
  obtain ⟨wj,_,ql,xl,_,tr,lim,up,_⟩ := gh_layer_core_extract Z core
  exact gh_layer_low_decode_read Z hw (ja_transitive_l _ P₀ tr up.2) (plain_jensen_limit_rud Z lim up)
    (ja_ordinal_subset_l P₀ tr lim.1 up.2 _ wj) ql xl ρ w L q x rfl rfl rfl rfl
  all_goals exact Z

#print axioms gh_layer_core_extract
#print axioms gh_layer_body_delta
#print axioms gh_layer_body_closed
#print axioms gh_layer_body_read
end UltimateL.Intro.RankMarker
