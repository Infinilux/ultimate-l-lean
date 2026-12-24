import UltimateL_WoodinSteelSharpWadgeAddresses
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SimultaneousHomogeneity
import YesMetaZFC.SetTheory.Card.SmallBound
/-! One normal-measure-large H makes complete small-valued colors agree on
any two increasing tuples of the same finite length. The same H works for
every internal arity: no countable choices of homogeneous sets are used. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 3000000 in
theorem homogeneous_small_colors {w κ U μ P S f : M.Domain}
    (hw : M.IsOmega w) (ok : M.IsOrdinal κ) (measure : Nm_measure_d (M:=M) κ U)
    (ws : Fseq_space_d I w κ S) (inf : M.IsInfiniteCardinal I w μ) (mk : M.mem μ κ)
    (size : M.CardinalLessOrEqual I P μ) (fn : M.IsSetFunctionFromTo I f S P) :
    ∃ H, M.mem H U ∧ ∀ n, M.mem n w → ∀ s t, Fn0_d n H s → Fn0_d n H t →
      M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
      ∀ p q, Rd_entry_d s p f → Rd_entry_d t q f → p=q := by
  obtainₛ T,hT := ⟪w × P⟫ using I
  obtain ⟨e,ef⟩ := ZF.infinite_product_l I Z hw inf inf.2 size hT
  obtainₛ V,pow := ⟪𝒫(S)⟫
  obtainₛ (point) A,af,arity := ⟪i ∈ T ↦ n ∈ w | ∃ p, kpair0_sat_l(i,n,p)⟫ using I
  case value =>
    intro i ti
    obtain ⟨n,nw,p,_,ip⟩ := (hT i).mp ti
    exact ⟨n,nw,⟨p,ip⟩,fun m ⟨q,im⟩ => (I.injective ip im).1⟩
  obtainₛ (point) F,cf,colors := ⟪i ∈ T ↦ X ∈ V | ∃ n p, kpair0_sat_l(i,n,p) ∧
    ∀ s, s ∈ X ↔ s ∈ S ∧ rd_entry0_sat_l(s,p,f)⟫ using I
  case value =>
    intro i ti
    obtain ⟨n,_,p,_,ip⟩ := (hT i).mp ti
    obtainₛ X,read := ⟪s ∈ S | rd_entry0_sat_l(s,p,f)⟫
    refine ⟨X,(pow X).mpr (fun s hs => ((read s).mp hs).1),⟨n,p,ip,read⟩,?_⟩
    rintro Y ⟨m,q,iq,other⟩
    obtain ⟨rfl,rfl⟩ := I.injective ip iq
    exact Z.1.eq_of_same_members X Y (fun s => (read s).trans (other s).symm)
  obtain ⟨H,hu,hom⟩ := mh_simultaneous_l Z hw ok measure.ultra measure.normal measure.complete
    ws pow mk ef (fn0_of_function_l K af) (fn0_of_function_l K cf)
  refine ⟨H,hu,?_⟩
  intro n nw s t sh th si ti p q sp tq
  obtain ⟨i,ip⟩ := I.total n p
  have ij := (hT i).mpr ⟨n,nw,p,fn.output_mem_of_pairMember sp,ip⟩
  have hA := (arity i n).mpr ⟨ij,p,ip⟩
  obtain ⟨X,_,ix⟩ := cf.2.2 i ij
  obtain ⟨_,n',p',ip',read⟩ := (colors i X).mp ix
  obtain ⟨rfl,rfl⟩ := I.injective ip ip'
  have sx := (read s).mpr ⟨fn.input_mem_of_pairMember sp,sp⟩
  rcases hom i n X hA ix with pos|neg
  · exact fn.1.2 t p q ((read t).mp (pos t th ti)).2 tq
  · exact (neg s sh si sx).elim

#print axioms homogeneous_small_colors
end UltimateL.Intro.RankMarker.SteelCaseTwo
