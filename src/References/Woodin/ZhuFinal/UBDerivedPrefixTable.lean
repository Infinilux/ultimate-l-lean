import UBDerivedFullDenseHit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- A row records one actual prefix condition set, order and complete
family of old dense subsets. The table is built in the ZFC HOD, not
by externally choosing countably many representatives. -/
def VpPrefixRow (Z : W.Models ZF) (ω A n t : W.Domain) : Prop :=
  ∃ C S D b,KPair_d W t C b∧KPair_d W b S D∧Fp_prefix_d Z ω A n C S∧
    ∀ Y,W.mem Y D↔Dense_set_d W C S C Y

include CW in
theorem vp_prefix_table {ω A P L : W.Domain} (prod : Fp_product_d Z ω A P L) :
    ∃ F B,W.IsSetFunctionFromTo J F ω B∧∀ n t,Entry_d W n t F→VpPrefixRow Z ω A n t := by
  let ρ : Env W 2 := ⟨fun i=>[ω,A].get i,fun _=>ω⟩
  let φ : BinarySchema 2 := {code:=closedₛ set[4] ⟪∃ C S D b,
    ⌜kpair0_m⌝ₚ(⌜(.bound 0 : Term 4)⌝ₛ,C,b) ∧ ⌜kpair0_m⌝ₚ(b,S,D) ∧
    ⌜fp_prefix_m⌝ₚ(⌜(.bound 2 : Term 4)⌝ₛ,⌜(.bound 3 : Term 4)⌝ₛ,⌜(.bound 1 : Term 4)⌝ₛ,C,S) ∧
    ∀ Y, Y ∈ D ↔ ⌜dense_set_m⌝ₚ(C,S,C,Y)⟫}
  -- The binary schema uses n at index 1 and t at index 0, hence
  -- after four binders n is 5, t is 4, omega is 6, A is 7.
  have sat n t : φ.denote ρ n t ↔ VpPrefixRow Z ω A n t := by
    simp only [φ,schema_eval,VpPrefixRow,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,fp_prefix_sat_l Z,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,dense_set_sat_l W Z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨B,coll⟩ := ZF.collection_exists_d Z φ ρ ω (fun n hn=>by
    obtain ⟨C,S,st⟩ := prod.prefix_l Z hn
    obtain ⟨D,ds⟩ := dense_family_l Z C S C
    obtain ⟨b,bp⟩ := J.total S D
    obtain ⟨t,tp⟩ := J.total C b
    exact ⟨t,(sat n t).mpr ⟨C,S,D,b,tp,bp,st,ds⟩⟩)
  obtain ⟨F,fn,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=ω) (Y:=B) coll
  exact ⟨F,B,fn,fun n t nt=>(sat n t).mp (read n t nt)⟩

#print axioms vp_prefix_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
