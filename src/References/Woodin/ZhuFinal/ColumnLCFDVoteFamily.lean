import ColumnLCFDVote
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2800000

/-- P is the *literal* old power set of all finite κ-tuples. The row
only contains old Y whose tuples have the actual requested length n. -/
set_predicate LCVoteRow / lcVoteRow_m (D w R Ar J Q H c len T z o κ P n a U) in M using C,Z,I,Z.1 :=
  ⟪∀Y,Y∈U↔Y∈P∧(∀b∈Y,Fn0_d(n,κ,b))∧LCVote(D,w,R,Ar,J,Q,H,c,len,T,z,o,κ,a,Y)⟫

theorem vote_row_exists (D w R Ar J Q H c len T z o κ P n a:M.Domain):
    ∃U,LCVoteRow C D w R Ar J Q H c len T z o κ P n a U:=by
  obtainₛ U,ur:=⟪Y∈P | (∀b∈Y,Fn0_d(n,κ,b))∧LCVote(D,w,R,Ar,J,Q,H,c,len,T,z,o,κ,a,Y)⟫
  exact ⟨U,ur⟩

set_predicate LCVoteFamily / lcVoteFamily_m (D w R Ar J Q H c len T z o κ S P F) in M using C,Z,I,Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(F)∧∀a U,rd_entry0_sat_l(a,U,F)↔a∈S∧
    ∃n∈w,Fn0_d(n,c,a)∧LCVoteRow(D,w,R,Ar,J,Q,H,c,len,T,z,o,κ,P,n,a,U)⟫

/-- Actual uniform family, no choice of arbitrary tuple codes and no
chosen representative of an HOD equivalence class. All existential
vote decisions are evaluated by one first-order formula. -/
theorem vote_family_exists {D w R Ar J Q H c len T z o κ S P:M.Domain}
    (ss:Fseq_space_d I w c S) :
    ∃F,LCVoteFamily C D w R Ar J Q H c len T z o κ S P F∧M.IsSetFunction I F∧M.IsDomainOf I S F:=by
  obtain ⟨PP,hP⟩:=ZF.exists_powerSet Z P
  obtainₛ (point) F,ff,fr:=⟪a∈S ↦ U∈PP |
    ∃n∈w,Fn0_d(n,c,a)∧LCVoteRow(D,w,R,Ar,J,Q,H,c,len,T,z,o,κ,P,n,a,U)⟫ using I
  case value =>
    intro a sa
    obtain ⟨n,nw,af⟩:=(ss a).mp sa
    have naf:=fn0_of_function_l K af
    obtain ⟨U,ur⟩:=vote_row_exists C D w R Ar J Q H c len T z o κ P n a
    refine ⟨U,(hP U).mpr (fun Y hy=>((ur Y).mp hy).1),⟨n,nw,naf,ur⟩,?_⟩
    rintro U' ⟨m,mw,ma,ur'⟩
    obtain rfl:=naf.domain_eq_l Z.1 ma
    exact Z.1.eq_of_same_members U U' (fun Y=>(ur Y).trans (ur' Y).symm)
  refine ⟨F,⟨ff.1.1,?_⟩,ff.1,ff.2.1⟩
  intro a U
  exact (fr a U)

include C in
theorem vote_family_row_read {D w R Ar J Q H c len T z o κ S P F a U n:M.Domain}
    (family:LCVoteFamily C D w R Ar J Q H c len T z o κ S P F)
    (au:Rd_entry_d a U F) (na:Fn0_d n c a):
    LCVoteRow C D w R Ar J Q H c len T z o κ P n a U:=by
  obtain ⟨_,m,_,ma,row⟩:=(family.2 a U).mp au
  obtain rfl:=na.domain_eq_l Z.1 ma
  exact row

include C in
theorem vote_family_unique {D w R Ar J Q H c len T z o κ S P F F':M.Domain}
    (l:LCVoteFamily C D w R Ar J Q H c len T z o κ S P F)
    (r:LCVoteFamily C D w R Ar J Q H c len T z o κ S P F'):F=F' :=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 l.1 r.1 (fun a u=>(l.2 a u).trans (r.2 a u).symm)

#print axioms vote_family_exists
#print axioms vote_family_row_read
#print axioms vote_family_unique
end UltimateL.RouteCol.LCFD
