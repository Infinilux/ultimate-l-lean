import UBBooleanCut
import YesMetaZFC.SetTheory.Card.RegularSmallUnion
import YesMetaZFC.SetTheory.Card.OrdinalImage

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

set_predicate PrunedForest / prunedForest_m (U E S) in M using J :=
  ⟪(∀ v ∈ S, v ∈ U) ∧
    ∀ p ∈ S, ∀ q ∈ U, rd_entry0_sat_l(q,p,E) → q ∈ S⟫

set_predicate PrunedSmallForest / prunedSmallForest_m (U E lam p S) in M using J :=
  ⟪PrunedForest(U,E,S) ∧ p ∈ S ∧ ∃ a ∈ lam, Formula.satisfies_cardinalLessOrEqual_iff(S,a)⟫

/-- Any small family of roots which individually admit small closed
forests has one small closed forest containing all roots. The choice
takes place only in the genuine ZFC ordinal-code model. -/
theorem pruned_small_forest_union (AC:M.Models ZFC)
    {w lam U E X μ:M.Domain} (hw:M.IsOmega w) (wlam:M.mem w lam)
    (reg:M.IsRegularCardinal J lam) (mlam:M.mem μ lam)
    (xm:M.CardinalLessOrEqual J X μ)
    (low:∀p,M.mem p X→∃S,PrunedSmallForest Z U E lam p S):
    ∃S,PrunedForest (M:=M) U E S∧M.MemberSubset X S∧
      ∃a,M.mem a lam∧M.CardinalLessOrEqual J S a := by
  let φ:BinarySchema 3 := ⟨closedₛ prunedSmallForest_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[lam,E,U].get i,fun _=>U⟩
  have read p S:φ.denote ρ p S↔PrunedSmallForest Z U E lam p S:=
    prunedSmallForest_sat_l Z Z.1 ((ρ.push p).push S) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨B,F,fn,law⟩:=ZFC.collect_choice_l J AC φ ρ X
    (fun p px=>(low p px).imp fun S h=>(read p S).mpr h)
  obtain ⟨Y,yr⟩:=ZF.exists_range_of_setFunction Z J fn.1 fn.2.1
  have fr:M.IsSetFunctionFromTo J F X Y:=⟨fn.1,fn.2.1,fun p px=>by
    obtain ⟨S,_,ps⟩:=fn.2.2 p px
    exact ⟨S,(yr S).mpr ⟨p,ps⟩,ps⟩⟩
  have fs:M.IsSetSurjectiveOnto J F X Y:=by
    intro S sy
    obtain ⟨p,ps⟩:=(yr S).mp sy
    exact ⟨p,fn.input_mem_of_pairMember ps,ps⟩
  obtain ⟨S,su⟩:=KP.exists_union K Y
  have bnd:=ZF.ordinal_image_bound_l J Z (reg.isCardinal.1.mem mlam) xm fr fs
  obtain ⟨a,alam,sz⟩:=ZFC.regular_small_union_l J AC hw wlam reg mlam bnd su
    (fun T ty=>by obtain ⟨p,pt⟩:=(yr T).mp ty; exact ((read p T).mp (law p T pt)).2.2)
  refine ⟨S,⟨?_,?_⟩,?_,a,alam,sz⟩
  · intro p ps
    obtain ⟨T,ty,pt⟩:=(su p).mp ps
    obtain ⟨j,jt⟩:=(yr T).mp ty
    exact ((read j T).mp (law j T jt)).1.1 p pt
  · intro p ps q qu qp
    obtain ⟨T,ty,pt⟩:=(su p).mp ps
    obtain ⟨j,jt⟩:=(yr T).mp ty
    exact (su q).mpr ⟨T,ty,((read j T).mp (law j T jt)).1.2 p pt q qu qp⟩
  · intro p px
    obtain ⟨T,_,pt⟩:=fn.2.2 p px
    exact (su p).mpr ⟨T,(yr T).mpr ⟨p,pt⟩,((read p T).mp (law p T pt)).2.1⟩

/-- A failed small-forest test has a genuine well-founded minimal
failure node. It cannot have fewer than λ many children, since all its
children already admit small forests. -/
theorem pruned_minimal_wide (AC:M.Models ZFC)
    {w lam κ U E p:M.Domain} (hw:M.IsOmega w) (wlam:M.mem w lam)
    (reg:M.IsRegularCardinal J lam) (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ)
    (wf:Wf_rel_d U E) (pu:M.mem p U)
    (bad:¬∃S,PrunedSmallForest Z U E lam p S):
    ∃a X R α F, M.mem a U∧ChildChart Z U E a X R α F∧
      M.MemberSubset lam α∧∀q,M.mem q X→∃S,PrunedSmallForest Z U E lam q S := by
  classical
  obtainₛ B,br:=⟪p ∈ U | ¬ ∃ S,PrunedSmallForest(U,E,lam,p,S)⟫
  obtain ⟨a,ab,min⟩:=wf B (fun x xb=>((br x).mp xb).1) ⟨p,(br p).mpr ⟨pu,bad⟩⟩
  have au:=((br a).mp ab).1
  obtain ⟨X,R,α,F,ch⟩:=child_chart_exists Z oκ uκ (E:=E) (p:=a)
  have low q (qx:M.mem q X):∃S,PrunedSmallForest Z U E lam q S:=by
    apply Classical.byContradiction
    intro no
    have ⟨qu,qa⟩:=(ch.1 q).mp qx
    exact min q ((br q).mpr ⟨qu,no⟩) qa
  have oa:=ch.2.2.2.1
  have alam:¬M.mem α lam:=by
    intro aa
    have ff:=fn0_function_l K ch.2.2.2.2.1
    have fi:M.IsSetInjectionFromTo J F X α:=⟨ff,fun q r i qi ri=> (child_index_laws Z oκ uκ ⟨X,R,α,F,ch,qi⟩ ⟨X,R,α,F,ch,ri⟩).1.mpr rfl⟩
    obtain ⟨S,sc,xs,β,blam,sz⟩:=pruned_small_forest_union Z AC hw wlam reg aa ⟨F,fi⟩ low
    obtainₛ T,tr:=⟪S ∪ {a}⟫
    have Tc:PrunedForest (M:=M) U E T:=by
      refine ⟨fun q qt=>((tr q).mp qt).elim (sc.1 q) (fun eq=>eq.symm ▸ au),?_⟩
      intro q qt r ru rq
      rcases (tr q).mp qt with qs|rfl
      · exact (tr r).mpr (.inl (sc.2 q qs r ru rq))
      · exact (tr r).mpr (.inl (xs r ((ch.1 r).mpr ⟨ru,rq⟩)))
    obtain ⟨γ,glam,inf,_,βg⟩:=ZF.common_cardinal_l J Z reg.isCardinal.1 wlam blam blam
    have smallS:M.CardinalLessOrEqual J S γ:=by
      obtain ⟨f,fi⟩:=sz
      obtain ⟨g,gi⟩:=βg
      exact ZF.exists_compositionInjection Z J fi gi
    have smallT:=ZF.infinite_insert_l J Z hw inf smallS tr
    exact ((br a).mp ab).2 ⟨T,Tc,(tr a).mpr (.inr rfl),γ,glam,smallT⟩
  refine ⟨a,X,R,α,F,au,ch,?_,low⟩
  rcases KP.ordinal_trichotomy_l K reg.isCardinal.1 oa with eq|lt|gt
  · exact eq ▸ fun _ h=>h
  · exact oa.transitive.memberSubset lt
  · exact (alam gt).elim

#print axioms pruned_small_forest_union
#print axioms pruned_minimal_wide
end UltimateL.RouteCol
