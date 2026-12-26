import ColumnLCFDClock
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCStampedSeen / lcStampedSeen_m (H r) in M :=
  ⟪∃i t e c U,rd_entry0_sat_l(i,t,H)∧LCRecord(t,e,c,U)∧r∈U⟫
set_predicate LCStampedFresh / lcStampedFresh_m (Q R H c) in M :=
  ⟪∃r∈R,LCQuery(Q,H,c,r)∧¬LCStampedSeen(H,r)⟫
set_predicate LCAdvance / lcAdvance_m (a c e) in M :=
  ⟪(a⊆c∧∀y,y∈e↔y∈c∨y=c)∨(c⊆a∧∀y,y∈e↔y∈a∨y=a)⟫

set_predicate LCStampedStep / lcStampedStep_m (Q R θ H t) in M :=
  ⟪∃a∈θ,LCClockLeast(H,a)∧
    ((∃c∈θ,∃U,∃e∈θ,LCStampedFresh(Q,R,H,c)∧
      (∀b∈c,¬LCStampedFresh(Q,R,H,b))∧
      (∀r,r∈U↔r∈R∧LCQuery(Q,H,c,r))∧
      LCAdvance(a,c,e)∧LCRecord(t,e,c,U))∨
    ((∀c∈θ,¬LCStampedFresh(Q,R,H,c))∧∃U,(∀r,¬r∈U)∧LCRecord(t,a,a,U)))⟫

include C in
theorem advance_identity {a c e e':M.Domain}
    (h:LCAdvance (M:=M) a c e) (h':LCAdvance (M:=M) a c e') : e=e' := by
  rcases h with ⟨ac,er⟩|⟨ca,er⟩ <;> rcases h' with ⟨ac',er'⟩|⟨ca',er'⟩
  · exact Z.1.eq_of_same_members _ _ fun r=>(er r).trans (er' r).symm
  · obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>⟨ac r,ca' r⟩
    exact Z.1.eq_of_same_members _ _ fun r=>(er r).trans (er' r).symm
  · obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>⟨ac' r,ca r⟩
    exact Z.1.eq_of_same_members _ _ fun r=>(er r).trans (er' r).symm
  · exact Z.1.eq_of_same_members _ _ fun r=>(er r).trans (er' r).symm

include C in
theorem advance_exists {θ a c:M.Domain}
    (oθ:M.IsOrdinal θ) (lim:∀x,M.mem x θ→∃y,M.mem y θ∧M.mem x y)
    (aθ:M.mem a θ) (cθ:M.mem c θ) : ∃e,M.mem e θ∧LCAdvance (M:=M) a c e := by
  have suc b (bθ:M.mem b θ):∃e,M.mem e θ∧(∀r,M.mem r e↔M.mem r b∨M.SameMembers r b):=by
    obtain ⟨e,eo,es⟩:=KP.ordinal_successor_l K (oθ.mem bθ)
    obtain ⟨y,yθ,by'⟩:=lim b bθ
    have sub:M.MemberSubset e y:=fun r re=>((es r).mp re).elim
      (fun rb=>(oθ.mem yθ).transitive b by' r rb) (fun eq=>(Z.1.eq_of_same_members _ _ eq).symm ▸ by')
    have eθ:M.mem e θ:=by
      rcases Structure.IsOrdinal.trichotomy Z.1 eo (oθ.mem yθ) (KP.difference_exists_d K) (KP.intersection_exists_d K e y) with eq|ey|ye
      · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ yθ
      · exact oθ.transitive y yθ e ey
      · exact (KP.mem_irrefl_d K y (sub y ye)).elim
    exact ⟨e,eθ,es⟩
  rcases oθ.wellOrder.linear.compare a aθ c cθ with eq|ac|ca
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    obtain ⟨e,eθ,er⟩:=suc a aθ
    exact ⟨e,eθ,.inl ⟨fun _ h=>h,er⟩⟩
  · obtain ⟨e,eθ,er⟩:=suc c cθ
    exact ⟨e,eθ,.inl ⟨(oθ.mem cθ).transitive a ac,er⟩⟩
  · obtain ⟨e,eθ,er⟩:=suc a aθ
    exact ⟨e,eθ,.inr ⟨(oθ.mem aθ).transitive c ca,er⟩⟩

include C in
theorem record_introduce (e c U:M.Domain):∃t,LCRecord (M:=M) t e c U:=by
  obtain ⟨v,cp⟩:=I.total c U
  obtain ⟨t,ep⟩:=I.total e v
  exact ⟨t,v,cp,ep⟩

include C in
theorem record_same {t t' e c U:M.Domain}
    (h:LCRecord (M:=M) t e c U) (h':LCRecord (M:=M) t' e c U):t=t':=by
  obtain ⟨v,cp,ep⟩:=h
  obtain ⟨v',cp',ep'⟩:=h'
  obtain rfl:=kpair_unique_l M Z.1 cp cp'
  exact kpair_unique_l M Z.1 ep ep'

theorem stamped_step_exists {Q θ R P H α:M.Domain}
    (reg:M.IsRegularCardinal I θ) (lim:∀x,M.mem x θ→∃y,M.mem y θ∧M.mem x y)
    (aθ:M.mem α θ)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U)
    (hf:M.IsSetFunctionFromTo I H α P) :
    ∃t,M.mem t P∧LCStampedStep (M:=M) Q R θ H t :=
by
  obtain ⟨a,aθ,clock,_⟩:=record_clock_exists C reg aθ space hf
  by_cases h:∃c,M.mem c θ∧LCStampedFresh (M:=M) Q R H c
  · obtainₛ V,vr:=⟪c∈θ | LCStampedFresh(Q,R,H,c)⟫
    obtain ⟨b,bθ,fb⟩:=h
    obtain ⟨c,cv,min⟩:=reg.isCardinal.1.wellOrder.least V (fun y=>fun yv=>((vr y).mp yv).1)
      ⟨b,(vr b).mpr ⟨bθ,fb⟩⟩
    obtain ⟨cθ,fc⟩:=(vr c).mp cv
    have least b (bc:M.mem b c):¬LCStampedFresh (M:=M) Q R H b:=by
      intro f
      rcases min b ((vr b).mpr ⟨reg.isCardinal.1.transitive c cθ b bc,f⟩) with eq|cb
      · exact KP.mem_irrefl_d K c ((Z.1.eq_of_same_members _ _ eq).symm ▸ bc)
      · exact KP.mem_irrefl_d K c ((reg.isCardinal.1.mem cθ).transitive b bc c cb)
    obtainₛ U,ur:=⟪r∈R | LCQuery(Q,H,c,r)⟫
    obtain ⟨e,eθ,ad⟩:=advance_exists C reg.isCardinal.1 lim aθ cθ
    obtain ⟨t,rec⟩:=record_introduce C e c U
    exact ⟨t,(space t).mpr ⟨e,c,U,eθ,cθ,fun r ru=>((ur r).mp ru).1,rec⟩,
      a,aθ,clock,.inl ⟨c,cθ,U,e,eθ,fc,least,ur,ad,rec⟩⟩
  · obtain ⟨U,emp⟩:=KP.exists_empty K
    obtain ⟨t,rec⟩:=record_introduce C a a U
    exact ⟨t,(space t).mpr ⟨a,a,U,aθ,aθ,fun r ru=>(emp r ru).elim,rec⟩,
      a,aθ,clock,.inr ⟨fun c cc f=>h ⟨c,cc,f⟩,U,emp,rec⟩⟩

include C in
theorem stamped_step_unique {Q θ R P H α t t':M.Domain}
    (reg:M.IsRegularCardinal I θ) (aθ:M.mem α θ)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U)
    (hf:M.IsSetFunctionFromTo I H α P)
    (l:LCStampedStep (M:=M) Q R θ H t) (r:LCStampedStep (M:=M) Q R θ H t'):t=t':=by
  obtain ⟨a,aθ',clk,l⟩:=l
  obtain ⟨a',a'θ,clk',r⟩:=r
  obtain ⟨b,bθ,_,unique⟩:=record_clock_exists C reg aθ space hf
  have ae: a=a':=(unique a aθ' clk).trans (unique a' a'θ clk').symm
  subst a'
  rcases l with ⟨c,cθ,U,e,eθ,fc,min,ur,ad,rc⟩|⟨no,U,emp,rc⟩
  · rcases r with ⟨c',c'θ,U',e',e'θ,fc',min',ur',ad',rc'⟩|⟨no,_,_,_⟩
    · have ce:c=c':=by
        rcases reg.isCardinal.1.wellOrder.linear.compare c cθ c' c'θ with eq|cc|cc
        · exact Z.1.eq_of_same_members _ _ eq
        · exact (min' c cc fc).elim
        · exact (min c' cc fc').elim
      subst c'
      obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>(ur r).trans (ur' r).symm
      obtain rfl:=advance_identity C ad ad'
      exact record_same C rc rc'
    · exact (no c cθ fc).elim
  · rcases r with ⟨c,cθ,_,_,_,fc,_,_,_,_⟩|⟨_,U',emp',rc'⟩
    · exact (no c cθ fc).elim
    · obtain rfl:=Z.1.eq_of_same_members U U' fun r=>⟨fun h=>(emp r h).elim,fun h=>(emp' r h).elim⟩
      exact record_same C rc rc'

#print axioms stamped_step_exists
#print axioms stamped_step_unique
end UltimateL.RouteCol.LCFD
