import UBOrdinalGameClosed
import UltimateL_WoodinGHHomogeneousComplement
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include Z in

/-- The critical high-completeness step for uncountable original
move alphabets. A measure-one set of histories admits a common
reply of any ordinal range strictly below completeness. -/
theorem ordinal_measure_vote {D U κ γ C f : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U)
    (complete : Ed_complete_d κ D U)
    (γk : M.mem γ κ) (cU : M.mem C U)
    (fn : Fn0_d D γ f) :
    ∃ a V, M.mem a γ ∧ M.mem V U ∧
      (∀ q, M.mem q V ↔ M.mem q C ∧ Rd_entry_d q a f) ∧
      ∀ b W', M.mem W' U →
        (∀ q, M.mem q W' ↔ M.mem q C ∧ Rd_entry_d q b f) → a=b := by
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z I γ
  obtain ⟨a,A,ag,aU,af,_⟩ := nm_small_fiber_l Z ultra complete γk inj fn
  obtain ⟨V,vU,vc,va⟩ := ultra.1.2.2.2 C A cU aU
  obtainₛ V',vv := ⟪q ∈ C | rd_entry0_sat_l(q,a,f)⟫
  have vV' : M.MemberSubset V V' := fun q qv=>(vv q).mpr ⟨vc q qv,((af q).mp (va q qv)).2⟩
  have sub : M.MemberSubset V' D := fun q qv=>ultra.1.1 C cU q ((vv q).mp qv).1
  have v'U := ultra.1.2.2.1 V V' vU vV' sub
  refine ⟨a,V',ag,v'U,vv,fun b W bw wb=>?_⟩
  obtain ⟨S,sU,sv,sw⟩ := ultra.1.2.2.2 V' W v'U bw
  obtain ⟨q,qs⟩ := ultra.2.1 S sU
  exact (fn0_function_l K fn).1.2 q a b ((vv q).mp (sv q qs)).2 ((wb q).mp (sw q qs)).2
#print axioms ordinal_measure_vote
end UltimateL.HODSeat.UBScaleSource
