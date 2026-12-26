import ColumnPresentedSmallFormula
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryWindowParameters
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A finite exact FOL interpreter on ordinal-indexed membership diagrams.
The two relation parameters [D,E] use the diagonal of D for the
carrier and E for the actual membership edges. -/
def VpSmall.graphKh : {n : Nat}→Kh_form_m n→VpSmall n 2
  | _,.falsum=>.exO (.neg (.eq 0 0))
  | _,.equal i j=>.eq i j
  | _,.member i j=>.bit 1 i j
  | _,.holds _=>.exO (.neg (.eq 0 0))
  | _,.neg φ=>.neg (.graphKh φ)
  | _,.conj φ ψ=>.and (.graphKh φ) (.graphKh ψ)
  | _,.existsE φ=>.exO (.and (.bit 0 0 0) (.graphKh φ))

include Z in
set_option maxHeartbeats 1400000 in
theorem vp_graph_Kh_read {η X D E B C F z : M.Domain}
    (sub : M.MemberSubset B η)
    (diag : ∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)
    (iso : Wc_iso_d B E C F) (empty : ∀u,¬M.mem u z)
    {n} (φ : Kh_form_m n) (a b : Fin n→M.Domain)
    (ab : ∀i,Rd_entry_d (a i) (b i) F) :
    (VpSmall.graphKh φ).nativeTruth η X a (fun i=>[D,E].get i)↔
      Kh_truth_d z (fun x=>M.mem x C) φ b := by
  have ff := fn0_function_l K iso.function
  induction φ with
  | falsum => exact ⟨fun ⟨_,_,h⟩=>h rfl,False.elim⟩
  | equal i j =>
    exact ⟨fun eq=>ff.1.2 _ _ _ (ab i) (eq ▸ ab j),
      fun eq=>iso.injective _ (ff.input_mem_of_pairMember (ab i)) _
        (ff.input_mem_of_pairMember (ab j)) _ (ff.output_mem_of_pairMember (ab i)) (ab i) (eq ▸ ab j)⟩
  | member i j =>
    exact iso.member _ (ff.input_mem_of_pairMember (ab i)) _ (ff.input_mem_of_pairMember (ab j))
      _ (ff.output_mem_of_pairMember (ab i)) _ (ff.output_mem_of_pairMember (ab j)) (ab i) (ab j)
  | holds i => exact ⟨fun ⟨_,_,h⟩=>(h rfl).elim,fun h=>(empty _ h).elim⟩
  | neg φ ih => exact not_congr (ih a b ab)
  | conj φ ψ ih jh => exact and_congr (ih a b ab) (jh a b ab)
  | existsE φ ih =>
    constructor
    · rintro ⟨i,ih',dg,h⟩
      obtain ⟨v,vc,iv⟩ := ff.2.2 i ((diag i).mpr ⟨ih',dg⟩)
      exact ⟨v,vc,(ih _ _ (Fin.cases iv ab)).mp h⟩
    · rintro ⟨v,vc,h⟩
      obtain ⟨i,ib,iv⟩ := iso.onto v vc
      exact ⟨i,sub i ib,((diag i).mp ib).2,(ih _ _ (Fin.cases iv ab)).mpr h⟩

/-- Literal exact original Formula truth, including unbounded quantifiers
*within that one actual collapsed carrier*. No ZF premise on the carrier. -/
theorem vp_graph_formula_read {η X D E B C F z s : M.Domain}
    (sub : M.MemberSubset B η)
    (diag : ∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)
    (iso : Wc_iso_d B E C F) (empty : ∀u,¬M.mem u z)
    (sc : M.mem s C)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (a b : Fin n→M.Domain)
    (ab : ∀i,Rd_entry_d (a i) (b i) F) :
    (VpSmall.graphKh (Kh_form_m.of_formula_l φ cl)).nativeTruth η X a (fun i=>[D,E].get i)↔
      Formula.satisfies (⟨fun i=>⟨b i,(fn0_function_l K iso.function).output_mem_of_pairMember (ab i)⟩,
        fun _=>⟨s,sc⟩⟩ : Env (rt_model_l C ⟨⟨s,sc⟩⟩) n) φ := by
  obtain ⟨c,Q,sm⟩ := il_smem_exists_l K ⟨s,sc⟩
  let ρ : Env (rt_model_l C ⟨⟨s,sc⟩⟩) n := ⟨fun i=>⟨b i,(fn0_function_l K iso.function).output_mem_of_pairMember (ab i)⟩,fun _=>⟨s,sc⟩⟩
  exact (vp_graph_Kh_read Z sub diag iso empty (Kh_form_m.of_formula_l φ cl) a b ab).trans
    ((kh_smem_truth_l I Z.1 z sm iso.transitive φ cl ⟨ρ.bound,ρ.free⟩).trans
      (smem_formula_l I sm _ φ ρ).symm)
#print axioms vp_graph_Kh_read
#print axioms vp_graph_formula_read
end UltimateL.RouteCol
