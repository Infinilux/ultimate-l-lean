import ColumnLCFDStampedRun
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure StampedStage (Q θ R P F H ι κ i : M.Domain) where
  pre : M.Domain
  a : M.Domain
  e : M.Domain
  c : M.Domain
  U : M.Domain
  prev : M.IsRestrictionOf I pre H i
  at' : LCAt (M:=M) H i e c U
  aθ : M.mem a θ
  eθ : M.mem e θ
  cθ : M.mem c θ
  clock : LCClockLeast (M:=M) pre a
  query : ∀r,M.mem r U↔M.mem r R∧LCQuery (M:=M) Q pre c r
  fresh : LCStampedFresh (M:=M) Q R pre c
  advance : LCAdvance (M:=M) a c e
  before : M.MemberSubset e κ
  -- The clock and proxy candidate are both strictly below the true terminal bound.
  aκ : M.mem a κ
  cκ : M.mem c κ
  -- The original run is retained in the interface, including its actual value space.
  fromRun : M.IsRestrictionOf I H F ι
  record : ∃t,M.mem t P∧Rd_entry_d i t H∧LCRecord (M:=M) t e c U

include C in
theorem ordinal_advance_members {θ a c e:M.Domain}
    (oθ:M.IsOrdinal θ) (aθ:M.mem a θ) (cθ:M.mem c θ)
    (ad:LCAdvance (M:=M) a c e):M.mem a e∧M.mem c e:=by
  rcases ad with ⟨ac,er⟩|⟨ca,er⟩
  · refine ⟨?_,(er c).mpr (.inr fun _=>Iff.rfl)⟩
    rcases oθ.wellOrder.linear.compare a aθ c cθ with eq|ac'|ca
    · exact (er a).mpr (.inr eq)
    · exact (er a).mpr (.inl ac')
    · exact (KP.mem_irrefl_d K c (ac c ca)).elim
  · refine ⟨(er a).mpr (.inr fun _=>Iff.rfl),?_⟩
    rcases oθ.wellOrder.linear.compare c cθ a aθ with eq|ca'|ac
    · exact (er c).mpr (.inr eq)
    · exact (er c).mpr (.inl ca')
    · exact (KP.mem_irrefl_d K a (ca a ac)).elim

theorem stamped_reflection {Q θ R P F:M.Domain}
    (hart:M.IsHartogsNumber I θ R)
    (rec:M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) F θ P)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U) :
    ∃ι κ H,M.mem ι θ∧M.mem κ θ∧M.IsRestrictionOf I H F ι∧LCClockLeast (M:=M) H κ∧
      (∀i,M.mem i ι→Nonempty (StampedStage C Q θ R P F H ι κ i))∧
      (∀i,M.mem i ι→∃r,M.mem r R∧LCStampedFirst (M:=M) H i r)∧
      (∀c,M.mem c θ→∀r,M.mem r R→LCQuery (M:=M) Q H c r→
        ∃i,M.mem i ι∧∃s:StampedStage C Q θ R P F H ι κ i,M.mem r s.U) :=by
  obtainₛ D,dr:=⟪i∈θ | LCStampedEmpty(F,i)⟫
  obtain ⟨i,ii,emp⟩:=stamped_stops C hart rec space
  obtain ⟨ι,id',min⟩:=hart.1.wellOrder.least D (fun j jd=>((dr j).mp jd).1)
    ⟨i,(dr i).mpr ⟨ii,emp⟩⟩
  obtain ⟨iθ,e,c,U,at',ue⟩:=(dr ι).mp id'
  obtain ⟨t,it,tr⟩:=at'
  obtain ⟨H,hr,κ,kθ,clock,stop⟩:=rec.2 ι iθ t it
  have old j (ji:M.mem j ι):¬LCStampedEmpty (M:=M) F j:=by
    intro emp
    have jt:=hart.1.transitive ι iθ j ji
    rcases min j ((dr j).mpr ⟨jt,emp⟩) with eq|ij
    · exact KP.mem_irrefl_d K ι ((Z.1.eq_of_same_members _ _ eq) ▸ ji)
    · exact KP.mem_irrefl_d K ι ((hart.1.mem iθ).transitive j ji ι ij)
  have no:∀c,M.mem c θ→¬ LCStampedFresh (M:=M) Q R H c:=by
    rcases stop with ⟨b,_,V,f,_,⟨r,rr,rd,_⟩,_,vr,_,record⟩|⟨no,_,_,_⟩
    · obtain ⟨_,_,eq⟩:=record_unique C tr record
      exact (ue r (eq.symm ▸ (vr r).mpr ⟨rr,rd⟩)).elim
    · exact no
  have stage j (ji:M.mem j ι):Nonempty (StampedStage C Q θ R P F H ι κ j):=by
    have jt:=hart.1.transitive ι iθ j ji
    obtain ⟨s,sp,js⟩:=rec.1.2.2.2 j jt
    obtain ⟨L,lr,a,aθ,clk,step⟩:=rec.2 j jt s js
    have lrH:M.IsRestrictionOf I L H j:=by
      refine ⟨lr.1,fun i v=>(lr.2 i v).trans ?_⟩
      refine ⟨fun h=>⟨h.1,(hr.2 i v).mpr ⟨(hart.1.mem iθ).transitive j ji i h.1,h.2⟩⟩,
        fun h=>⟨h.1,((hr.2 i v).mp h.2).2⟩⟩
    have jsH:Rd_entry_d j s H:=(hr.2 j s).mpr ⟨ji,js⟩
    rcases step with ⟨b,bθ,V,f,fθ,fresh,_,vr,adv,record⟩|⟨_,V,emp,record⟩
    · have end' : LCRecordEnd (M:=M) H j f:=⟨s,b,V,jsH,record⟩
      have bd:=clock.1 j f end'
      have mems:=ordinal_advance_members C hart.1 aθ bθ adv
      exact ⟨⟨L,a,f,b,V,lrH,⟨s,jsH,record⟩,aθ,fθ,bθ,clk,vr,fresh,adv,bd,
        bd a mems.1,bd b mems.2,hr,⟨s,sp,jsH,record⟩⟩⟩
    · exact (old j ji ⟨a,a,V,⟨s,js,record⟩,emp⟩).elim
  refine ⟨ι,κ,H,iθ,kθ,hr,clock,stage,?_,?_⟩
  · intro j ji
    obtain ⟨s⟩:=stage j ji
    obtain ⟨r,rr,q,notseen⟩:=s.fresh
    refine ⟨r,rr,⟨⟨s.e,s.c,s.U,s.at',(s.query r).mpr ⟨rr,q⟩⟩,?_⟩⟩
    rintro i ij e c U ⟨v,iv,vr⟩ ru
    exact notseen ⟨i,v,e,c,U,(s.prev.2 i v).mpr ⟨ij,iv⟩,vr,ru⟩
  · intro b bθ r rr q
    have seen:LCStampedSeen (M:=M) H r:=Classical.byContradiction (fun h=>no b bθ ⟨r,rr,q,h⟩)
    obtain ⟨j,s,e,c,U,js,rec',ru⟩:=seen
    have ji:=((hr.2 j s).mp js).1
    obtain ⟨v⟩:=stage j ji
    obtain ⟨_,_,eq⟩:=stamped_at_unique C ⟨hr.1,fun i v w iv iw=>rec.1.2.1.2 i v w ((hr.2 i v).mp iv).2 ((hr.2 i w).mp iw).2⟩ ⟨s,js,rec'⟩ v.at'
    exact ⟨j,ji,v,eq ▸ ru⟩

#print axioms stamped_reflection
end UltimateL.RouteCol.LCFD
