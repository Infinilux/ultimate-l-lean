import ColumnLCFDTupleCode
import ColumnLCFDStrongStepOne
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2000000

/-- The exact paper S(a,fa,Y) using the reflected countable tuple:
only its first n entries are used. Full local tuples and their
restrictions are actual object-model functions, not a chosen chart. -/
set_predicate LCVoteSet / lcVoteSet_m (D H len n κ f Y V) in M using C,Z,I,Z.1 :=
  ⟪∀j,j∈V↔j∈len∧∃e c U F,LCAt(H,j,e,c,U)∧LCTupleRank(D,c,f,F)∧
    ∃b∈Y,Fn0_d(n,κ,b)∧b⊆F⟫

theorem vote_set_exists (D H len n κ f Y:M.Domain):
    ∃V,LCVoteSet C D H len n κ f Y V:=by
  obtainₛ V,vr:=⟪j∈len | ∃e c U F,LCAt(H,j,e,c,U)∧LCTupleRank(D,c,f,F)∧
    ∃b∈Y,Fn0_d(n,κ,b)∧b⊆F⟫
  exact ⟨V,vr⟩

include C in
theorem vote_set_stage_read {φ:UnarySchema 3} {Pack θ R w Ar J D n f Y V i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (v:LCVoteSet C D T.H T.len n T.κ f Y V):
    M.mem i V↔∃F,LCTupleRank C D s.c f F∧∃b,M.mem b Y∧Fn0_d n T.κ b∧M.MemberSubset b F:=by
  refine (v i).trans ⟨?_,fun ⟨F,rank,b,hb,bf,sub⟩=>⟨ii,s.e,s.c,s.U,F,s.at',rank,b,hb,bf,sub⟩⟩
  rintro ⟨_,e,c,U,F,at',rank,b,hb,bf,sub⟩
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact ⟨F,rank,b,hb,bf,sub⟩

/-- A vote is defined by existence of *any* valid real name of the
support, rather than by its strategic-goodness witness. This is the
literal first-order formula from which the whole family will be
defined in the old HOD parameter model. -/
set_predicate LCVote / lcVote_m (D w R Ar J Q H c len T z o κ a Y) in M using C,Z,I,Z.1 :=
  ⟪∃n∈w,∃f∈R,∃F V,Fn0_d(n,c,a)∧LCTupleRank(D,c,f,F)∧a⊆F∧
    LCVoteSet(D,H,len,n,κ,f,Y,V)∧LCGXLarge(w,R,Ar,J,Q,H,c,len,T,z,o,V)⟫

include C in
theorem vote_read {D w R Ar J Q H c len T z o κ a Y n:M.Domain}
    (na:Fn0_d n c a) (nw:M.mem n w):
    LCVote C D w R Ar J Q H c len T z o κ a Y↔
      ∃ f F V,M.mem f R∧LCTupleRank C D c f F∧M.MemberSubset a F∧
      LCVoteSet C D H len n κ f Y V∧LCGXLarge C w R Ar J Q H c len T z o V:=by
  refine ⟨?_,fun ⟨f,F,V,fr,r,s,v,l⟩=>⟨n,nw,f,fr,F,V,na,r,s,v,l⟩⟩
  rintro ⟨m,mw,f,fr,F,V,ma,r,s,v,l⟩
  obtain rfl:=na.domain_eq_l Z.1 ma
  exact ⟨f,F,V,fr,r,s,v,l⟩

#print axioms vote_set_stage_read
#print axioms vote_read
end UltimateL.RouteCol.LCFD
