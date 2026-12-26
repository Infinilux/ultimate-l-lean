import ColumnLCFDExhaustionStep
import YesMetaZFC.SetTheory.CollectionChoice
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCFirst / lcFirst_m (F i r) in M :=
  ⟪(∃U,rd_entry0_sat_l(i,U,F)∧r∈U)∧
    ∀j∈i,∀V,rd_entry0_sat_l(j,V,F)→¬r∈V⟫

set_predicate LCFirstIn / lcFirstIn_m (R F i r) in M :=
  ⟪r∈R∧LCFirst(F,i,r)⟫

set_predicate LCEmptyAt / lcEmptyAt_m (F i) in M :=
  ⟪∃U,rd_entry0_sat_l(i,U,F)∧∀r,¬r∈U⟫

theorem exhaustion_nonempty_first {Q R D θ F i U:M.Domain}
    (rec:M.IsRecursiveSequence I (LCStep (M:=M) Q R D) F θ)
    (ii:M.mem i θ) (iu:Rd_entry_d i U F) (ne:∃r,M.mem r U) :
    ∃r,M.mem r R∧LCFirst (M:=M) F i r := by
  obtain ⟨H,hr,step⟩:=rec.2 i ii U iu
  rcases step with ⟨c,_,fresh,_,ur⟩|⟨_,emp⟩
  · obtain ⟨r,rr,test,no⟩:=fresh
    refine ⟨r,rr,⟨⟨U,iu,(ur r).mpr ⟨rr,test⟩⟩,?_⟩⟩
    intro j ji V jv rv
    exact no ⟨j,V,(hr.2 j V).mpr ⟨ji,jv⟩,rv⟩
  · obtain ⟨r,ru⟩:=ne
    exact (emp r ru).elim

theorem exhaustion_stops {Q R D θ F:M.Domain}
    (hart:M.IsHartogsNumber I θ R)
    (rec:M.IsRecursiveSequence I (LCStep (M:=M) Q R D) F θ) :
    ∃i,M.mem i θ∧LCEmptyAt (M:=M) F i := by
  classical
  apply Classical.byContradiction
  intro no
  have hit i (ii:M.mem i θ) : ∃r,M.mem r R∧LCFirst (M:=M) F i r := by
    obtain ⟨U,iu⟩:=(rec.1.2.2 i).mp ii
    have ne:∃r,M.mem r U:=by
      apply Classical.byContradiction
      intro empty
      exact no ⟨i,ii,U,iu,fun r ru=>empty ⟨r,ru⟩⟩
    exact exhaustion_nonempty_first C rec ii iu ne
  let ρ:Env M 2:=⟨fun i=>[F,R].get i,fun _=>F⟩
  let φ:BinarySchema 2:=⟨closedₛ lcFirstIn_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat i r : φ.denote ρ i r ↔ M.mem r R∧LCFirst (M:=M) F i r := by
    simp only [φ,ρ,schema_eval,lcFirstIn_sat_l Z.1]
    rfl
  obtain ⟨Y,g,gf,gr⟩:=ZFC.collect_choice_l I C φ ρ θ
    (fun i ii=>by obtain ⟨r,rr,h⟩:=hit i ii; exact ⟨r,(sat ..).mpr ⟨rr,h⟩⟩)
  have gR:M.IsSetFunctionFromTo I g θ R := ⟨gf.1,gf.2.1,fun i ii=>by
    obtain ⟨r,_,ir⟩:=gf.2.2 i ii
    exact ⟨r,((sat ..).mp (gr i r ir)).1,ir⟩⟩
  have gi:M.IsSetInjectionFromTo I g θ R := ⟨gR,fun i j r ir jr=>by
    have ii:=gf.input_mem_of_pairMember ir
    have jj:=gf.input_mem_of_pairMember jr
    have hi:=((sat ..).mp (gr i r ir)).2
    have hj:=((sat ..).mp (gr j r jr)).2
    rcases hart.1.wellOrder.linear.compare i ii j jj with eq|ij|ji
    · exact Z.1.eq_of_same_members _ _ eq
    · obtain ⟨U,iu,ru⟩:=hi.1
      exact (hj.2 i ij U iu ru).elim
    · obtain ⟨U,ju,ru⟩:=hj.1
      exact (hi.2 j ji U ju ru).elim⟩
  exact KP.mem_irrefl_d K θ ((hart.2 θ hart.1).mpr ⟨g,gi⟩)

theorem exhaustion_least_stop {Q R D θ F:M.Domain}
    (hart:M.IsHartogsNumber I θ R)
    (rec:M.IsRecursiveSequence I (LCStep (M:=M) Q R D) F θ) :
    ∃κ H,M.mem κ θ∧M.IsOrdinal κ∧M.IsRestrictionOf I H F κ∧
    (∀i,M.mem i κ→∃r,M.mem r R∧LCFirst (M:=M) F i r)∧
    (∀c,M.mem c D→∀r,M.mem r R→LCQuery (M:=M) Q H c r→
      ∃j V,M.mem j κ∧Rd_entry_d j V H∧M.mem r V) := by
  obtainₛ A,ar := ⟪i∈θ | LCEmptyAt(F,i)⟫
  obtain ⟨i,ii,empty⟩:=exhaustion_stops C hart rec
  obtain ⟨κ,kA,least⟩:=hart.1.wellOrder.least A (fun j ja=>((ar j).mp ja).1)
    ⟨i,(ar i).mpr ⟨ii,empty⟩⟩
  have kθ:=((ar κ).mp kA).1
  obtain ⟨U,ku,ue⟩:=((ar κ).mp kA).2
  obtain ⟨H,hr,step⟩:=rec.2 κ kθ U ku
  have old i (ik:M.mem i κ) : ¬LCEmptyAt (M:=M) F i:=by
    intro emp
    have it:=hart.1.transitive κ kθ i ik
    rcases least i ((ar i).mpr ⟨it,emp⟩) with eq|ki
    · exact KP.mem_irrefl_d K κ ((Z.1.eq_of_same_members _ _ eq) ▸ ik)
    · exact KP.mem_irrefl_d K κ ((hart.1.mem kθ).transitive i ik κ ki)
  refine ⟨κ,H,kθ,hart.1.mem kθ,hr,?_,?_⟩
  · intro i ik
    have it:=hart.1.transitive κ kθ i ik
    obtain ⟨V,iv⟩:=(rec.1.2.2 i).mp it
    have ne:∃r,M.mem r V:=by
      apply Classical.byContradiction
      intro emp
      exact old i ik ⟨V,iv,fun r rv=>emp ⟨r,rv⟩⟩
    exact exhaustion_nonempty_first C rec it iv ne
  · intro c cc r rr test
    have seen:LCSeen (M:=M) H r:=by
      apply Classical.byContradiction
      intro no
      rcases step with ⟨b,_,⟨t,tr,bt,_⟩,_,ur⟩|⟨none,_⟩
      · exact ue t ((ur t).mpr ⟨tr,bt⟩)
      · exact none c cc ⟨r,rr,test,no⟩
    obtain ⟨j,V,jv,rv⟩:=seen
    exact ⟨j,V,((hr.2 j V).mp jv).1,jv,rv⟩

#print axioms exhaustion_nonempty_first
#print axioms exhaustion_stops
#print axioms exhaustion_least_stop
end UltimateL.RouteCol.LCFD
