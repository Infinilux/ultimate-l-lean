import PresentedCountableSelect
import UltimateL_WoodinGHBlockOrder
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

structure NormSum (w κ S B E:M.Domain):Prop where
  carrier:∀ p,M.mem p B↔∃ i a η,M.mem i w∧Rd_entry_d i η S∧M.mem a η∧J.Codes p a i
  well:M.IsSetCodedWellOrder J E B
  compare:∀ p q i j a b η ξ, M.mem i w→M.mem j w→Rd_entry_d i η S→Rd_entry_d j ξ S→
    M.mem a η→M.mem b ξ→J.Codes p a i→J.Codes q b j→
    (Rd_entry_d p q E↔M.mem i j∨(i=j∧M.mem a b))

theorem norm_sum_order {w κ S:M.Domain}
    (hw:M.IsOmega w) (ord:M.IsOrdinal κ) (sf:M.IsSetFunctionFromTo J S w κ) :
    ∃ B E,NormSum Z w κ S B E := by
  obtainₛ P,hP:=⟪κ × w⟫ using J
  obtain ⟨L,_,lr,wo,_⟩:=ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J ord
    (show M.MemberSubset κ κ from fun _ h=>h)
  obtain ⟨T,tWell,lex⟩:=gh_block_order Z wo (hw.isOrdinal K) hP
  obtainₛ B,br:=⟪p∈P | ∃ i∈w,∃ a η,rd_entry0_sat_l(i,η,S)∧a∈η∧kpair0_sat_l(p,a,i)⟫ using J
  have sub:M.MemberSubset B P:=fun p hp=>((br p).mp hp).1
  have read p:M.mem p B↔∃ i a η,M.mem i w∧Rd_entry_d i η S∧M.mem a η∧J.Codes p a i:=by
    constructor
    · rintro h
      obtain ⟨_,i,iw,a,η,ie,ae,pai⟩:=(br p).mp h
      exact ⟨i,a,η,iw,ie,ae,pai⟩
    · rintro ⟨i,a,η,iw,ie,ae,pai⟩
      exact (br p).mpr ⟨(hP p).mpr ⟨a,ord.transitive η (sf.output_mem_of_pairMember ie) a ae,i,iw,pai⟩,
        i,iw,a,η,ie,ae,pai⟩
  obtainₛ E,rel,er:=⟪p,q ∈ B | rd_entry0_sat_l(p,q,T)⟫ using J
  have ew:M.IsSetCodedWellOrder J E B:=by
    refine ⟨⟨rel.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
    · intro x xb xx
      exact tWell.linear.2.1.1 x (sub x xb) ((er x x).mp xx).2.2
    · intro x xb y yb z zb xy yz
      exact (er x z).mpr ⟨xb,zb,tWell.linear.2.1.2 x (sub x xb) y (sub y yb) z (sub z zb)
        ((er x y).mp xy).2.2 ((er y z).mp yz).2.2⟩
    · intro x xb y yb
      rcases tWell.linear.2.2 x (sub x xb) y (sub y yb) with eq|xy|yx
      · exact .inl eq
      · exact .inr (.inl ((er x y).mpr ⟨xb,yb,xy⟩))
      · exact .inr (.inr ((er y x).mpr ⟨yb,xb,yx⟩))
    · intro D db ne
      obtain ⟨x,xd,least⟩:=tWell.least D (fun y yd=>sub y (db y yd)) ne
      exact ⟨x,xd,fun y yd=>(least y yd).imp id (fun xy=>(er x y).mpr ⟨db x xd,db y yd,xy⟩)⟩
  refine ⟨B,E,read,ew,?_⟩
  intro p q i j a b η ξ iw jw ie je ae be pai qbj
  have ak:=ord.transitive η (sf.output_mem_of_pairMember ie) a ae
  have bk:=ord.transitive ξ (sf.output_mem_of_pairMember je) b be
  have pb:=(read p).mpr ⟨i,a,η,iw,ie,ae,pai⟩
  have qb:=(read q).mpr ⟨j,b,ξ,jw,je,be,qbj⟩
  refine ((er p q).trans (and_iff_right pb)).trans
    ((and_iff_right qb).trans ((lex p q a b i j ak bk iw jw pai qbj).trans ?_))
  exact or_congr Iff.rfl (and_congr_right fun _=> (lr a b).trans
    (and_iff_right ak |>.trans (and_iff_right bk)))

#print axioms norm_sum_order
end UltimateL.RouteUniform
