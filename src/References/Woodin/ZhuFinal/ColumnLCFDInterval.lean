import ColumnLCFDStampedReflect
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCInterval / lcInterval_m (H i b) in M :=
  ⟪(∃e c U,LCAt(H,i,e,c,U)∧b∈e)∧
    ∀j∈i,∀e c U,LCAt(H,j,e,c,U)→¬b∈e⟫

include C in
/-- Every member of the genuine least upper clock is covered by some
actual earlier record endpoint. -/
theorem clock_covered {θ R P H a κ b:M.Domain}
    (oθ:M.IsOrdinal θ) (kθ:M.mem κ θ)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U)
    (hf:M.IsSetFunctionFromTo I H a P)
    (clock:LCClockLeast (M:=M) H κ) (bk:M.mem b κ):
    ∃i e c U,M.mem i a∧LCAt (M:=M) H i e c U∧M.mem b e :=by
  have bθ:=oθ.transitive κ kθ b bk
  apply Classical.byContradiction
  intro no
  apply clock.2 b bk
  intro i e end' r re
  obtain ⟨t,c,U,it,tr⟩:=end'
  have ia:=hf.input_mem_of_pairMember it
  obtain ⟨e',c',U',eθ,_,_,tr'⟩:=(space t).mp (hf.output_mem_of_pairMember it)
  obtain ⟨rfl,_,_⟩:=record_unique C tr tr'
  rcases oθ.wellOrder.linear.compare e eθ b bθ with eq|eb|be
  · exact (Z.1.eq_of_same_members _ _ eq) ▸ re
  · exact (oθ.mem bθ).transitive e eb r re
  · exact (no ⟨i,e,c,U,ia,⟨t,it,tr⟩,be⟩).elim

theorem interval_owner {θ R P H a κ b:M.Domain}
    (oθ:M.IsOrdinal θ) (kθ:M.mem κ θ) (oa:M.IsOrdinal a)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U)
    (hf:M.IsSetFunctionFromTo I H a P) (clock:LCClockLeast (M:=M) H κ) (bk:M.mem b κ):
    ∃i,M.mem i a∧LCInterval (M:=M) H i b:=by
  obtain ⟨i,e,c,U,ia,hit,be⟩:=clock_covered C oθ kθ space hf clock bk
  obtainₛ D,dr:=⟪j∈a | ∃e c U,LCAt(H,j,e,c,U)∧b∈e⟫
  obtain ⟨j,jd,min⟩:=oa.wellOrder.least D (fun x xd=>((dr x).mp xd).1)
    ⟨i,(dr i).mpr ⟨ia,e,c,U,hit,be⟩⟩
  obtain ⟨ja,h⟩:=(dr j).mp jd
  refine ⟨j,ja,⟨h,?_⟩⟩
  intro k kj e c U at' be
  rcases min k ((dr k).mpr ⟨oa.transitive j ja k kj,e,c,U,at',be⟩) with eq|jk
  · exact KP.mem_irrefl_d K j ((Z.1.eq_of_same_members _ _ eq).symm ▸ kj)
  · exact KP.mem_irrefl_d K j ((oa.mem ja).transitive k kj j jk)

include C in
theorem interval_unique {H a i j b:M.Domain} (oa:M.IsOrdinal a) (ia:M.mem i a) (ja:M.mem j a)
    (l:LCInterval (M:=M) H i b) (r:LCInterval (M:=M) H j b):i=j:=by
  rcases oa.wellOrder.linear.compare i ia j ja with eq|ij|ji
  · exact Z.1.eq_of_same_members _ _ eq
  · obtain ⟨e,c,U,at',be⟩:=l.1
    exact (r.2 i ij e c U at' be).elim
  · obtain ⟨e,c,U,at',be⟩:=r.1
    exact (l.2 j ji e c U at' be).elim

include C in
theorem at_restrict {H L a i e c U:M.Domain} (hr:M.IsRestrictionOf I L H a):
    LCAt (M:=M) L i e c U↔M.mem i a∧LCAt (M:=M) H i e c U:=by
  constructor
  · rintro ⟨t,it,tr⟩
    exact ⟨((hr.2 i t).mp it).1,t,((hr.2 i t).mp it).2,tr⟩
  · rintro ⟨ia,t,it,tr⟩
    exact ⟨t,(hr.2 i t).mpr ⟨ia,it⟩,tr⟩

include C in
theorem first_restrict {H L a i r:M.Domain} (oa:M.IsOrdinal a) (ia:M.mem i a)
    (hr:M.IsRestrictionOf I L H a):
    LCStampedFirst (M:=M) L i r↔LCStampedFirst (M:=M) H i r:=by
  constructor
  · intro h
    obtain ⟨e,c,U,at',ru⟩:=h.1
    exact ⟨⟨e,c,U,((at_restrict C hr).mp at').2,ru⟩,
      fun j ji e c U at'=>h.2 j ji e c U ((at_restrict C hr).mpr ⟨oa.transitive i ia j ji,at'⟩)⟩
  · intro h
    obtain ⟨e,c,U,at',ru⟩:=h.1
    exact ⟨⟨e,c,U,(at_restrict C hr).mpr ⟨ia,at'⟩,ru⟩,
      fun j ji e c U at'=>h.2 j ji e c U ((at_restrict C hr).mp at').2⟩

include C in
theorem interval_restrict {H L a i b:M.Domain} (oa:M.IsOrdinal a) (ia:M.mem i a)
    (hr:M.IsRestrictionOf I L H a):
    LCInterval (M:=M) L i b↔LCInterval (M:=M) H i b:=by
  constructor
  · intro h
    obtain ⟨e,c,U,at',be⟩:=h.1
    exact ⟨⟨e,c,U,((at_restrict C hr).mp at').2,be⟩,
      fun j ji e c U at'=>h.2 j ji e c U ((at_restrict C hr).mpr ⟨oa.transitive i ia j ji,at'⟩)⟩
  · intro h
    obtain ⟨e,c,U,at',be⟩:=h.1
    exact ⟨⟨e,c,U,(at_restrict C hr).mpr ⟨ia,at'⟩,be⟩,
      fun j ji e c U at'=>h.2 j ji e c U ((at_restrict C hr).mp at').2⟩

#print axioms interval_owner
#print axioms first_restrict
#print axioms interval_restrict
end UltimateL.RouteCol.LCFD
