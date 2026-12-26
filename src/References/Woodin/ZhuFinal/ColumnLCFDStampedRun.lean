import ColumnLCFDStampedStep
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def lc_stamped_schema : BinarySchema 3 :=
  ⟨closedₛ lcStampedStep_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
include C in
theorem lc_stamped_read (Q R θ H t:M.Domain):
    lc_stamped_schema.denote (⟨fun i=>[Q,R,θ].get i,fun _=>Q⟩:Env M 3) H t↔
    LCStampedStep (M:=M) Q R θ H t:=by
  simp only [lc_stamped_schema,schema_eval,lcStampedStep_sat_l Z.1]
  rfl

theorem stamped_sequence {Q θ R P:M.Domain}
    (reg:M.IsRegularCardinal I θ) (lim:∀x,M.mem x θ→∃y,M.mem y θ∧M.mem x y)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U) :
    ∃F,M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) F θ P∧
      ∀G,M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) G θ P→G=F :=by
  let ρ:Env M 3:=⟨fun i=>[Q,R,θ].get i,fun _=>Q⟩
  have total : M.IsClassFunctionOnSequencesInBelow I (lc_stamped_schema.denote ρ) θ P:=by
    rintro H ⟨_,α,aθ,_,hf⟩
    obtain ⟨t,_,step⟩:=stamped_step_exists C reg lim aθ space hf (Q:=Q)
    exact ⟨t,(lc_stamped_read C ..).mpr step,fun u us=>stamped_step_unique C reg aθ space hf ((lc_stamped_read C ..).mp us) step⟩
  have maps : M.MapsSequencesInBelowInto I (lc_stamped_schema.denote ρ) θ P:=by
    rintro H t ⟨_,α,aθ,_,hf⟩ ht
    obtain ⟨s,sp,step⟩:=stamped_step_exists C reg lim aθ space hf (Q:=Q)
    exact stamped_step_unique C reg aθ space hf step ((lc_stamped_read C ..).mp ht) ▸ sp
  obtain ⟨F,rec,unique⟩:=ZF.recursiveSequenceIn_existsUnique Z I ρ lc_stamped_schema reg.isCardinal.1 total maps
  refine ⟨F,⟨rec.1,?_⟩,?_⟩
  · intro i ii t it
    obtain ⟨H,hr,step⟩:=rec.2 i ii t it
    exact ⟨H,hr,(lc_stamped_read C ..).mp step⟩
  · intro G gr
    apply unique G
    refine ⟨gr.1,?_⟩
    intro i ii t it
    obtain ⟨H,hr,step⟩:=gr.2 i ii t it
    exact ⟨H,hr,(lc_stamped_read C ..).mpr step⟩

set_predicate LCAt / lcAt_m (F i e c U) in M :=
  ⟪∃t,rd_entry0_sat_l(i,t,F)∧LCRecord(t,e,c,U)⟫
set_predicate LCStampedFirst / lcStampedFirst_m (F i r) in M :=
  ⟪(∃ e c U,LCAt(F,i,e,c,U)∧r∈U)∧
     ∀j∈i,∀e c U,LCAt(F,j,e,c,U)→¬r∈U⟫
set_predicate LCStampedEmpty / lcStampedEmpty_m (F i) in M :=
  ⟪∃e c U,LCAt(F,i,e,c,U)∧∀r,¬r∈U⟫
set_predicate LCStampedFirstIn / lcStampedFirstIn_m (R F i r) in M :=
  ⟪r∈R∧LCStampedFirst(F,i,r)⟫

include C in
theorem stamped_at_unique {F i e c U e' c' U':M.Domain}
    (ff:M.IsSetFunction I F) (l:LCAt (M:=M) F i e c U) (r:LCAt (M:=M) F i e' c' U') :
    e=e'∧c=c'∧U=U':=by
  obtain ⟨t,it,tr⟩:=l
  obtain ⟨s,is,sr⟩:=r
  obtain rfl:=ff.2 i t s it is
  exact record_unique C tr sr

theorem stamped_first {Q θ R P F i e c U:M.Domain}
    (rec:M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) F θ P)
    (ii:M.mem i θ) (at':LCAt (M:=M) F i e c U) (ne:∃r,M.mem r U) :
    ∃r,M.mem r R∧LCStampedFirst (M:=M) F i r:=by
  obtain ⟨t,it,tr⟩:=at'
  obtain ⟨H,hr,a,_,_,step⟩:=rec.2 i ii t it
  rcases step with ⟨b,bθ,V,f,fθ,fresh,_,vr,ad,record⟩|⟨_,V,emp,record⟩
  · obtain ⟨_,_,rfl⟩:=record_unique C tr record
    obtain ⟨r,rr,q,no⟩:=fresh
    refine ⟨r,rr,⟨⟨e,c,U,⟨t,it,tr⟩,(vr r).mpr ⟨rr,q⟩⟩,?_⟩⟩
    rintro j ji f b V ⟨s,js,sr⟩ rv
    exact no ⟨j,s,f,b,V,(hr.2 j s).mpr ⟨ji,js⟩,sr,rv⟩
  · obtain ⟨_,_,rfl⟩:=record_unique C tr record
    obtain ⟨r,ru⟩:=ne
    exact (emp r ru).elim

theorem stamped_stops {Q θ R P F:M.Domain}
    (hart:M.IsHartogsNumber I θ R)
    (rec:M.IsRecursiveSequenceIn I (LCStampedStep (M:=M) Q R θ) F θ P)
    (space:∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U) :
    ∃i,M.mem i θ∧LCStampedEmpty (M:=M) F i:=by
  apply Classical.byContradiction
  intro no
  have hit i (ii:M.mem i θ):∃r,M.mem r R∧LCStampedFirst (M:=M) F i r:=by
    obtain ⟨t,tp,it⟩:=rec.1.2.2.2 i ii
    obtain ⟨e,c,U,_,_,_,tr⟩:=(space t).mp tp
    have at':LCAt (M:=M) F i e c U:=⟨t,it,tr⟩
    have ne:∃r,M.mem r U:=by
      apply Classical.byContradiction
      intro emp
      exact no ⟨i,ii,e,c,U,at',fun r ru=>emp ⟨r,ru⟩⟩
    exact stamped_first C rec ii at' ne
  let ρ:Env M 2:=⟨fun i=>[F,R].get i,fun _=>F⟩
  let φ:BinarySchema 2:=⟨closedₛ lcStampedFirstIn_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat i r:φ.denote ρ i r↔M.mem r R∧LCStampedFirst (M:=M) F i r:=by
    simp only [φ,ρ,schema_eval,lcStampedFirstIn_sat_l Z.1]
    rfl
  obtain ⟨Y,g,gf,gr⟩:=ZFC.collect_choice_l I C φ ρ θ
    (fun i ii=>by obtain ⟨r,rr,h⟩:=hit i ii; exact ⟨r,(sat ..).mpr ⟨rr,h⟩⟩)
  have gR:M.IsSetFunctionFromTo I g θ R:=⟨gf.1,gf.2.1,fun i ii=>by
    obtain ⟨r,_,ir⟩:=gf.2.2 i ii
    exact ⟨r,((sat ..).mp (gr i r ir)).1,ir⟩⟩
  have inj:M.IsSetInjectionFromTo I g θ R:=⟨gR,fun i j r ir jr=>by
    have ii:=gf.input_mem_of_pairMember ir
    have jj:=gf.input_mem_of_pairMember jr
    have hi:=((sat ..).mp (gr i r ir)).2
    have hj:=((sat ..).mp (gr j r jr)).2
    rcases hart.1.wellOrder.linear.compare i ii j jj with eq|ij|ji
    · exact Z.1.eq_of_same_members _ _ eq
    · obtain ⟨e,c,U,h,ru⟩:=hi.1
      exact (hj.2 i ij e c U h ru).elim
    · obtain ⟨e,c,U,h,ru⟩:=hj.1
      exact (hi.2 j ji e c U h ru).elim⟩
  exact KP.mem_irrefl_d K θ ((hart.2 θ hart.1).mpr ⟨g,inj⟩)

#print axioms stamped_sequence
#print axioms stamped_stops
end UltimateL.RouteCol.LCFD
