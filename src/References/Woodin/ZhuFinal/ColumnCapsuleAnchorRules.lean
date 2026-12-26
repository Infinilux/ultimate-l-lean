import ColumnCapsuleMixedDown
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberProgram
import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpNumericDomainBad / vpNumericDomainBad_m (i c v D₀ A k dt one) in M using Z.1 :=
  ⟪i∈D₀ ∧ Nr_tag_coord_d(A,k,dt,i,c) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(v,one)⟫
set_predicate VpNumericEdgeBad / vpNumericEdgeBad_m (i j p c v w D₀ R₀ A k rt one) in M using Z.1 :=
  ⟪i∈w∧j∈D₀∧kpair0_sat_l(p,i,j)∧Nr_tag_coord_d(A,k,rt,p,c)∧
    ((rd_entry0_sat_l(i,j,R₀)∧¬ Formula.satisfies_extensionalEq_iff_eq(v,one))∨
      (¬ rd_entry0_sat_l(i,j,R₀)∧Formula.satisfies_extensionalEq_iff_eq(v,one)))⟫
set_predicate VpNumericRootBad / vpNumericRootBad_m (c v A k t row one) in M using Z.1 :=
  ⟪Nr_tag_coord_d(A,k,t,row,c)∧¬ Formula.satisfies_extensionalEq_iff_eq(v,one)⟫

noncomputable abbrev vpNumericDomainRule (U D₀ A k dt one : M.Domain) : Af_rule M where
  arity := 3
  parameters := 5
  carrier := U
  args := fun i=>[D₀,A,k,dt,one].get i
  guard := vpNumericDomainBad_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  closed := by apply vpNumericDomainBad_m_freeClosed <;> rfl
  bounded := by dsimp [vpNumericDomainBad_m]; exact .conj (.mem ..) (.conj (nr_tag_coord_delta_l ..) (.neg (.atom ..)))
  queries := [(1,2)]
noncomputable abbrev vpNumericEdgeRule (U w D₀ R₀ A k rt one : M.Domain) : Af_rule M where
  arity := 5
  parameters := 7
  carrier := U
  args := fun i=>[w,D₀,R₀,A,k,rt,one].get i
  guard := vpNumericEdgeBad_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
  closed := by apply vpNumericEdgeBad_m_freeClosed <;> rfl
  bounded := by dsimp [vpNumericEdgeBad_m]; exact .conj (.mem ..) (.conj (.mem ..) (.conj (kpair0_delta_l ..)
    (.conj (nr_tag_coord_delta_l ..) (.disj (.conj (rd_entry0_delta_l ..) (.neg (.atom ..)))
      (.conj (.neg (rd_entry0_delta_l ..)) (.atom ..))))))
  queries := [(3,4)]
noncomputable abbrev vpNumericRootRule (U A k t row one : M.Domain) : Af_rule M where
  arity := 2
  parameters := 5
  carrier := U
  args := fun i=>[A,k,t,row,one].get i
  guard := vpNumericRootBad_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  closed := by apply vpNumericRootBad_m_freeClosed <;> rfl
  bounded := by dsimp [vpNumericRootBad_m]; exact .conj (nr_tag_coord_delta_l ..) (.neg (.atom ..))
  queries := [(0,1)]

include Z in
theorem vp_numeric_domain_reject {U D₀ A k dt one f : M.Domain} :
    (vpNumericDomainRule U D₀ A k dt one).reject_d f ↔
      ∃i c v,M.mem i U∧M.mem c U∧M.mem v U∧VpNumericDomainBad (M:=M) i c v D₀ A k dt one∧Rd_entry_d c v f := by
  constructor
  · rintro ⟨v,hv,guard,read⟩
    exact ⟨v 0,v 1,v 2,hv 0,hv 1,hv 2,(vpNumericDomainBad_sat_l Z _ ..).mp guard,
      read (1,2) (.head _)⟩
  · rintro ⟨i,c,v,iu,cu,vu,bad,read⟩
    let η : Fin 3→M.Domain := fun j=>[i,c,v].get j
    refine ⟨η,Fin.cases iu (Fin.cases cu (Fin.cases vu (fun j=>j.elim0))),?_,?_⟩
    · exact (vpNumericDomainBad_sat_l Z _ ..).mpr bad
    · intro r rr
      rcases List.mem_singleton.mp rr with rfl
      exact read

include Z in
theorem vp_numeric_edge_reject {U w D₀ R₀ A k rt one f : M.Domain} :
    (vpNumericEdgeRule U w D₀ R₀ A k rt one).reject_d f ↔
      ∃i j p c v,M.mem i U∧M.mem j U∧M.mem p U∧M.mem c U∧M.mem v U∧
      VpNumericEdgeBad (M:=M) i j p c v w D₀ R₀ A k rt one∧Rd_entry_d c v f := by
  constructor
  · rintro ⟨v,hv,guard,read⟩
    exact ⟨v 0,v 1,v 2,v 3,v 4,hv 0,hv 1,hv 2,hv 3,hv 4,(vpNumericEdgeBad_sat_l Z _ ..).mp guard,
      read (3,4) (.head _)⟩
  · rintro ⟨i,j,p,c,v,iu,ju,pu,cu,vu,bad,read⟩
    let η : Fin 5→M.Domain := fun k=>[i,j,p,c,v].get k
    refine ⟨η,Fin.cases iu (Fin.cases ju (Fin.cases pu (Fin.cases cu (Fin.cases vu (fun j=>j.elim0))))),?_,?_⟩
    · exact (vpNumericEdgeBad_sat_l Z _ ..).mpr bad
    · intro r rr
      rcases List.mem_singleton.mp rr with rfl
      exact read

include Z in
theorem vp_numeric_root_reject {U A k t row one f : M.Domain} :
    (vpNumericRootRule U A k t row one).reject_d f ↔
      ∃c v,M.mem c U∧M.mem v U∧VpNumericRootBad (M:=M) c v A k t row one∧Rd_entry_d c v f := by
  constructor
  · rintro ⟨v,hv,guard,read⟩
    exact ⟨v 0,v 1,hv 0,hv 1,(vpNumericRootBad_sat_l Z _ ..).mp guard,read (0,1) (.head _)⟩
  · rintro ⟨c,v,cu,vu,bad,read⟩
    let η : Fin 2→M.Domain := fun j=>[c,v].get j
    refine ⟨η,Fin.cases cu (Fin.cases vu (fun j=>j.elim0)),?_,?_⟩
    · exact (vpNumericRootBad_sat_l Z _ ..).mpr bad
    · intro r rr
      rcases List.mem_singleton.mp rr with rfl
      exact read

#print axioms vp_numeric_domain_reject
#print axioms vp_numeric_edge_reject
#print axioms vp_numeric_root_reject
end UltimateL.RouteCol

