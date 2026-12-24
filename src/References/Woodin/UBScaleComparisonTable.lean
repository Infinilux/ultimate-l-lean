import UBScaleSourceFromTests
import UBScaleFullLimit
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ScaleComparisonSet / scaleComparisonSet_m (w R Λ Y F T n f g A) in M using Z, Z.1 :=
  ⟪A ⊆ R ∧ ∀ r ∈ R, r ∈ A ↔ ∃ a, ScaleFields(a,Λ,Y,F,T,n,f,g) ∧ PackedComparison(w,a,r)⟫

include Z in
theorem comparison_set_unique {w R Λ Y F T n f g A B : M.Domain}
    (p : ScaleComparisonSet Z w R Λ Y F T n f g A)
    (q : ScaleComparisonSet Z w R Λ Y F T n f g B) : A=B := by
  exact Z.1.eq_of_same_members _ _ fun r=>⟨fun h=>(q.2 r (p.1 r h)).mpr ((p.2 r (p.1 r h)).mp h),
    fun h=>(p.2 r (q.1 r h)).mpr ((q.2 r (q.1 r h)).mp h)⟩

include Z in
theorem actual_comparison_set {w R Λ Y F T n f g A : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g) (sub : M.MemberSubset A R)
    (read : ∀ r x y, ScaleDecode w f g r x y →
      (M.mem r A ↔ ScaleComparison Z w Λ Y F T n x y)) :
    ScaleComparisonSet Z w R Λ Y F T n f g A := by
  refine ⟨sub,fun r rR=>?_⟩
  obtain ⟨a,fields⟩ := scale_fields_exists Z Λ Y F T n f g
  obtain ⟨x,y,dec⟩ := scale_decode_exists Z idx.fst idx.snd (fn0_of_function_l K ((real.2 r).mp rR))
  refine (read r x y dec).trans ((packed_comparison_read Z fields idx.fst idx.snd dec).symm.trans ?_)
  refine ⟨fun h=>⟨a,fields,h⟩,?_⟩
  rintro ⟨a',fields',h⟩
  -- The fixed fields determine the actual finite parameter tuple.
  obtain ⟨u,v,t,p,q,ha,hu,hv,ht,hp,hq⟩ := fields
  obtain ⟨u',v',t',p',q',ha',hu',hv',ht',hp',hq'⟩ := fields'
  obtain rfl := kpair_unique_l M Z.1 hq' hq
  obtain rfl := kpair_unique_l M Z.1 hp' hp
  obtain rfl := kpair_unique_l M Z.1 ht' ht
  obtain rfl := kpair_unique_l M Z.1 hv' hv
  obtain rfl := kpair_unique_l M Z.1 hu' hu
  obtain rfl := kpair_unique_l M Z.1 ha' ha
  exact h

include Z in
theorem actual_ub_comparison_table {w R Λ Y F T f g : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (source : ∀ n, M.mem n w → ∃ A, M.MemberSubset A R ∧ AllTreeTests Z w A ∧
      ∀ r x y, ScaleDecode w f g r x y →
          (M.mem r A ↔ ScaleComparison Z w Λ Y F T n x y)) :
    ∃ P G, M.IsPowerSetOf P R ∧ M.IsSetFunctionFromTo I G w P ∧
      ∀ n A, Rd_entry_d n A G → AllTreeTests Z w A ∧
        ∀ r x y, ScaleDecode w f g r x y →
          (M.mem r A ↔ ScaleComparison Z w Λ Y F T n x y) := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  have total n (nw : M.mem n w) : ∃ A, ScaleComparisonSet Z w R Λ Y F T n f g A := by
    obtain ⟨A,sub,ub,read⟩ := source n nw
    exact ⟨A,actual_comparison_set Z real idx sub read⟩
  have unique n A B (p : ScaleComparisonSet Z w R Λ Y F T n f g A)
      (q : ScaleComparisonSet Z w R Λ Y F T n f g B) : A=B := comparison_set_unique Z p q
  have bound n A (_ : M.mem n w) (p : ScaleComparisonSet Z w R Λ Y F T n f g A) : M.mem A P :=
    (pow A).mpr p.1
  obtainₛ (point) G,gf,readG := ⟪n ∈ w ↦ A ∈ P | ScaleComparisonSet(w,R,Λ,Y,F,T,n,f,g,A)⟫ using I
  refine ⟨P,G,pow,gf,fun n A nA=>?_⟩
  obtain ⟨A',sub,ub,read⟩ := source n (gf.input_mem_of_pairMember nA)
  have eq := comparison_set_unique Z ((readG n A).mp nA).2 (actual_comparison_set Z real idx sub read)
  exact eq.symm ▸ ⟨ub,read⟩

#print axioms actual_ub_comparison_table
end UltimateL.HODSeat.UBScaleSource
