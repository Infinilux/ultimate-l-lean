import UltimateL_WoodinGHSteelScaleFromReflection
import UBScaleFullLimit

/-! DMT 7.2: assemble the actual ordinary scale in the original native
model, with the full ordinal-valued norm limit inequality. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The ordinary scale limit axiom with actual canonical ordinal
ranks. For each coordinate the norm at the limit is at most the
eventual value along the convergent sequence. -/
def GhSteelFullLimit (w κ Q F T U : M.Domain) : Prop :=
  ∀ x A, Fn0_d w U A → Fn0_d w w x →
    (∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ i, M.mem i w → ¬ M.mem i m →
      ∀ y, Rd_entry_d i y A → PrefixAgreement n w x y) →
    (∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z a b, Rd_entry_d i y A → Rd_entry_d j z A →
          NormValue Z w κ Q F T n y a → NormValue Z w κ Q F T n z b → a = b) →
    M.mem x U ∧ ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ y a b, Rd_entry_d i y A →
        NormValue Z w κ Q F T n x a → NormValue Z w κ Q F T n y b →
        (a = b ∨ M.mem a b)

set_option maxHeartbeats 5000000 in
/-- The full ordinary scale construction from the pointwise
Suslin/co-Suslin reflection premise of DMT 7.2. The target U may be
non-OD. In the original model this constructs its ordinary tree and
one set-function of ordinal ranks on omega times U, satisfying the
full norm inequality at limits. Low pointclass complexity for the
two extended norm comparisons is not asserted here. -/
theorem gh_woodin_native_scale_of_scs_reflection {w R θ A S U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M:=M) w v) (ur : M.MemberSubset U R)
    (sound : ∀ x, M.mem x R → ∀ B, M.MemberSubset B R → Rt_truth_d B R φ (v x) → M.mem x U)
    (reflect : ∀ x, M.mem x U → ∃ B, GhTwoSuslin Z w R B ∧ Rt_truth_d B R φ (v x)) :
    ∃ κ Q F T D η G, M.IsOrdinal κ ∧ M.IsCartesianProduct J Q w κ ∧
      Fseq_space_d J w Q F ∧ Tree_d F T ∧ (Od_d U → Od_d T) ∧
      (∀ x, M.mem x U ↔ Tp_projection_d J w w Q F T x) ∧
      M.IsCartesianProduct J D w U ∧ M.IsOrdinal η ∧ M.IsSetFunctionFromTo J G D η ∧
      (∀ i a, Rd_entry_d i a G ↔ M.mem i D ∧ IndexedNorm Z w κ Q F T i a) ∧
      (∀ n, M.mem n w → ∀ x y a b, NormValue Z w κ Q F T n x a →
        NormValue Z w κ Q F T n y b →
        (ScaleComparison Z w κ Q F T n x y ↔ a = b ∨ M.mem a b)) ∧
      GhSteelFullLimit Z w κ Q F T U := by
  obtain ⟨κ,Q,F,T,ord,prod,space,tree,od,read⟩ :=
    tree_from_unbounded_pointwise_same_model_od_trees Z real.1
      (gh_woodin_pointwise_od_trees_of_scs_reflection Z real ad dc th sub seed all minimum φ names ur sound reflect)
  obtain ⟨D,η,G,pd,oη,fn,ng⟩ := actual_norm_graph Z real.1 ord prod space (fun x xu => (read x).mp xu)
  refine ⟨κ,Q,F,T,D,η,G,ord,prod,space,tree,od,read,pd,oη,fn,ng,
    fun n nw x y a b na nb => norm_values_read Z real.1 ord nw prod na nb,?_⟩
  intro x h hf xf converges stable
  exact actual_ordinary_scale_limit Z real.1 ord prod space
    (fun y _ => (read y).symm) (fun y yu => fn0_of_function_l K ((real.2 y).mp (ur y yu)))
    hf xf converges stable

#print axioms gh_woodin_native_scale_of_scs_reflection
end UltimateL.Intro.RankMarker
