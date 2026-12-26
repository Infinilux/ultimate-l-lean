import ColumnLCFDExhaustionStop
import ColumnVpGrowingClock

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCRecord / lcRecord_m (t e c U) in M :=
  ⟪∃v,kpair0_sat_l(v,c,U)∧kpair0_sat_l(t,e,v)⟫
set_predicate LCRecordEnd / lcRecordEnd_m (H i e) in M :=
  ⟪∃t c U,rd_entry0_sat_l(i,t,H)∧LCRecord(t,e,c,U)⟫
set_predicate LCClockBound / lcClockBound_m (H a) in M :=
  ⟪∀i e,LCRecordEnd(H,i,e)→e⊆a⟫
set_predicate LCClockLeast / lcClockLeast_m (H a) in M :=
  ⟪LCClockBound(H,a)∧∀b∈a,¬LCClockBound(H,b)⟫

include C in
theorem record_unique {t e c U e' c' U':M.Domain}
    (h:LCRecord (M:=M) t e c U) (h':LCRecord (M:=M) t e' c' U') :
    e=e'∧c=c'∧U=U' := by
  obtain ⟨v,cp,ep⟩:=h
  obtain ⟨v',cp',ep'⟩:=h'
  obtain ⟨rfl,rfl⟩:=I.injective ep ep'
  exact ⟨rfl,I.injective cp cp'⟩

include C in
theorem record_space (θ R:M.Domain) :
    ∃P,∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U := by
  obtain ⟨S,ps⟩:=ZF.exists_powerSet Z R
  obtain ⟨T,tp⟩:=ZF.exists_cartesianProduct Z I θ S
  obtain ⟨P,pp⟩:=ZF.exists_cartesianProduct Z I θ T
  refine ⟨P,fun t=>?_⟩
  constructor
  · intro ht
    obtain ⟨e,et,v,vt,ep⟩:=(pp t).mp ht
    obtain ⟨c,ct,U,us,cp⟩:=(tp v).mp vt
    exact ⟨e,c,U,et,ct,(ps U).mp us,v,cp,ep⟩
  · rintro ⟨e,c,U,et,ct,us,v,cp,ep⟩
    exact (pp t).mpr ⟨e,et,v,(tp v).mpr ⟨c,ct,U,(ps U).mpr us,cp⟩,ep⟩

include C in
/-- Every bounded history of genuine records has a literal least
upper clock strictly below the regular local Hartogs number. -/
theorem record_clock_exists {θ R P H a:M.Domain}
    (reg:M.IsRegularCardinal I θ) (aθ:M.mem a θ)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U)
    (hf:M.IsSetFunctionFromTo I H a P) :
    ∃b,M.mem b θ∧LCClockLeast (M:=M) H b∧
      ∀b',M.mem b' θ→LCClockLeast (M:=M) H b'→b'=b := by
  obtainₛ (point) G,gf,gr := ⟪i∈a ↦ e∈θ | LCRecordEnd(H,i,e)⟫ using I
  case value =>
    intro i ia
    obtain ⟨t,tp,it⟩:=hf.2.2 i ia
    obtain ⟨e,c,U,et,_,_,r⟩:=(space t).mp tp
    refine ⟨e,et,⟨t,c,U,it,r⟩,?_⟩
    intro e' h
    obtain ⟨s,b,V,is,r'⟩:=h
    obtain rfl:=hf.1.2 i t s it is
    exact (record_unique C r r').1
  obtain ⟨X,xr⟩:=ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have gx:M.IsSetFunctionFromTo I G a X := ⟨gf.1,gf.2.1,fun i ia=>by
    obtain ⟨e,_,ie⟩:=gf.2.2 i ia
    exact ⟨e,(xr e).mpr ⟨i,ie⟩,ie⟩⟩
  have xs:M.IsSetSurjectiveOnto I G a X := fun e ex=>by
    obtain ⟨i,ie⟩:=(xr e).mp ex
    exact ⟨i,gf.input_mem_of_pairMember ie,ie⟩
  have sub:M.MemberSubset X θ:=fun e ex=>by
    obtain ⟨i,ie⟩:=(xr e).mp ex
    exact gf.output_mem_of_pairMember ie
  obtain ⟨id,idf⟩:=ZF.exists_identityBijection Z I a
  have small:=ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem aθ) ⟨id,idf.1⟩ gx xs
  obtain ⟨d,dθ,bd⟩:=(ZF.small_subset_bounded_l I Z reg sub aθ small).exists_bound
  have db:LCClockBound (M:=M) H d := by
    intro i e h r re
    obtain ⟨t,c,U,it,record⟩:=h
    have ia:=hf.input_mem_of_pairMember it
    obtain ⟨e',eθ,ie⟩:=gf.2.2 i ia
    obtain ⟨t',c',U',it',record'⟩:=((gr i e').mp ie).2
    obtain rfl:=hf.1.2 i t t' it it'
    obtain rfl:=(record_unique C record record').1
    rcases bd e ((xr e).mpr ⟨i,ie⟩) with eq|ed
    · exact eq ▸ re
    · exact (reg.isCardinal.1.mem dθ).transitive e ed r re
  obtainₛ Y,yr := ⟪b∈θ | LCClockBound(H,b)⟫
  obtain ⟨b,by',least⟩:=reg.isCardinal.1.wellOrder.least Y (fun y yy=>((yr y).mp yy).1)
    ⟨d,(yr d).mpr ⟨dθ,db⟩⟩
  have bθ:=((yr b).mp by').1
  have bb:=((yr b).mp by').2
  have min e (eb:M.mem e b):¬LCClockBound (M:=M) H e:=by
    intro h
    rcases least e ((yr e).mpr ⟨reg.isCardinal.1.transitive b bθ e eb,h⟩) with eq|be
    · exact KP.mem_irrefl_d K b ((Z.1.eq_of_same_members _ _ eq).symm ▸ eb)
    · exact KP.mem_irrefl_d K b ((reg.isCardinal.1.mem bθ).transitive e eb b be)
  refine ⟨b,bθ,⟨bb,min⟩,?_⟩
  intro b' b'θ h
  rcases reg.isCardinal.1.wellOrder.linear.compare b' b'θ b bθ with eq|eb|be
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (min b' eb h.1).elim
  · exact (h.2 b be bb).elim

#print axioms record_space
#print axioms record_clock_exists
end UltimateL.RouteCol.LCFD
