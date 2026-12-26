import ColumnLCFDGXCommon
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXWinner / lcGXWinner_m (w R Ar J Q H c len T z o A role σ) in M using C,Z,I,Z.1 :=
  ⟪(role=z∧∃V,LCGXPayoff(w,R,Ar,J,Q,H,c,len,A,V)∧Gm_win_d[true] (w,R,T,V,σ))∨
    (role=o∧∃B V,(∀i,i∈B↔i∈len∧i∉A)∧
      LCGXPayoff(w,R,Ar,J,Q,H,c,len,B,V)∧Gm_win_d[false] (w,R,T,V,σ))⟫
set_predicate LCGXLarge / lcGXLarge_m (w R Ar J Q H c len T z o A) in M using C,Z,I,Z.1 :=
  ⟪A⊆len∧∃role σ,LCGXWinner(w,R,Ar,J,Q,H,c,len,T,z,o,A,role,σ)⟫
set_predicate LCGXWitnessCode / lcGXWitnessCode_m (w R Ar J Q H c len T idx z o A r) in M using C,Z,I,Z.1 :=
  ⟪r∈R∧∃t∈R,∃v∈R,GhSplit(w,r,t,v)∧
    ∃role σ,rd_entry0_sat_l(z,role,t)∧re_sat_l(idx,v,σ)∧LCGXWinner(w,R,Ar,J,Q,H,c,len,T,z,o,A,role,σ)⟫

include C in
theorem gx_winner_shape {w R Ar J Q H c len T z o A role σ:M.Domain}
    (win:LCGXWinner C w R Ar J Q H c len T z o A role σ):
    (role=z∨role=o)∧M.IsSetFunctionFromTo I σ T w:=by
  rcases win with ⟨eq,_,_,win⟩|⟨eq,_,_,_,_,win⟩
  · exact ⟨.inl (Z.1.eq_of_same_members _ _ eq),win.1⟩
  · exact ⟨.inr (Z.1.eq_of_same_members _ _ eq),win.1⟩

include C in
theorem gx_witness_code_exists {w R Ar J Q H c len T idx z o A:M.Domain}
    (real:Baire_d I w R) (number:Gs_number_d I w T idx)
    (zw:M.mem z w) (ow:M.mem o w)
    (large:LCGXLarge C w R Ar J Q H c len T z o A):
    ∃r,LCGXWitnessCode C w R Ar J Q H c len T idx z o A r:=by
  obtain ⟨_,role,σ,win⟩:=large
  obtain ⟨role',sf⟩:=gx_winner_shape C win
  have rw:M.mem role w:=role'.elim (fun h=>h.symm ▸ zw) (fun h=>h.symm ▸ ow)
  obtain ⟨v,vr,dec⟩:=gs_encode_l I Z real number.function sf
  obtain ⟨t,tf,tr⟩:=ZF.exists_constantFunction Z I (source:=w) rw
  have tR:M.mem t R:=(real.2 t).mpr tf
  obtain ⟨r,rr,split⟩:=gh_split_pair Z real tR vr
  exact ⟨r,rr,t,tR,v,vr,split,role,σ,(tr z role).mpr ⟨zw,rfl⟩,gs_decode_re Z number dec,win⟩

include C in
theorem gx_witness_code_read {w R Ar J Q H c len T idx z o A r t v role σ:M.Domain}
    (real:Baire_d I w R) (code:LCGXWitnessCode C w R Ar J Q H c len T idx z o A r)
    (tr:M.mem t R) (split:GhSplit Z w r t v)
    (mark:Rd_entry_d z role t) (decode:Re_d I idx v σ):
    LCGXWinner C w R Ar J Q H c len T z o A role σ:=by
  obtain ⟨_,t',_,v',_,spl,role',σ',mk,dec,win⟩:=code
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl
  obtain rfl:=((real.2 t).mp tr).1.2 z role role' mark mk
  obtain rfl:=re_unique_l I Z.1 dec decode
  exact win

theorem gx_code_counted_family {w R Ar J Q H c len T idx z o S:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (number:Gs_number_d I w T idx)
    (zw:M.mem z w) (ow:M.mem o w)
    (sf:M.IsSetFunction I S)
    (total:∀i,M.mem i w→∃A,Rd_entry_d i A S)
    (large:∀i A,M.mem i w→Rd_entry_d i A S→LCGXLarge C w R Ar J Q H c len T z o A):
    ∃F,M.mem F R∧
      (∀role σ,LCGXFamilyRow C w R Ar J idx z o F role σ→
        ∃i A,M.mem i w∧Rd_entry_d i A S∧LCGXWinner C w R Ar J Q H c len T z o A role σ)∧
      (∀i A,M.mem i w→Rd_entry_d i A S→∃role σ,LCGXFamilyRow C w R Ar J idx z o F role σ∧
        LCGXWinner C w R Ar J Q H c len T z o A role σ):=by
  let ψ:BinarySchema 13:=⟨closedₛ[by
    exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      lcGXWitnessCode_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩]
    .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 15))
      (lcGXWitnessCode_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
        (.bound 11) (.bound 12) (.bound 13) (.bound 14) .newest (.bound 1)))⟩
  let η:Env M 13:=⟨fun i=>[w,R,Ar,J,Q,H,c,len,T,idx,z,o,S].get i,fun _=>w⟩
  have pr i r:ψ.denote η i r↔∃A,Rd_entry_d i A S∧LCGXWitnessCode C w R Ar J Q H c len T idx z o A r:=by
    simp only [ψ,η,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,lcGXWitnessCode_sat_l C]
    rfl
  obtain ⟨Y,G,gf,gr⟩:=ZFC.collect_choice_l I C ψ η w (fun i iw=>by
    obtain ⟨A,ia⟩:=total i iw
    obtain ⟨r,code⟩:=gx_witness_code_exists C real number zw ow (large i A iw ia)
    exact ⟨r,(pr i r).mpr ⟨A,ia,code⟩⟩)
  have gfR:M.IsSetFunctionFromTo I G w R:=⟨gf.1,gf.2.1,fun i iw=>by
    obtain ⟨r,_,ir⟩:=gf.2.2 i iw
    obtain ⟨A,ia,code⟩:=(pr i r).mp (gr i r ir)
    exact ⟨r,code.1,ir⟩⟩
  obtain ⟨F,fr,read⟩:=vp_real_sequence_code Z real prod inj gfR
  refine ⟨F,fr,?_,?_⟩
  · intro role σ row
    obtain ⟨i,iw,r,rr,rF,t,tr,v,vr,spl,mark,_,dec⟩:=row
    have ir:=(read i r iw rr).mpr rF
    obtain ⟨A,ia,code⟩:=(pr i r).mp (gr i r ir)
    exact ⟨i,A,iw,ia,gx_witness_code_read C real code tr spl mark dec⟩
  · intro i A iw ia
    obtain ⟨r,rr,ir⟩:=gfR.2.2 i iw
    obtain ⟨A',ia',code⟩:=(pr i r).mp (gr i r ir)
    obtain rfl:=sf.2 i A A' ia ia'
    obtain ⟨_,t,tr,v,vr,spl,role,σ,mark,dec,win⟩:=code
    exact ⟨role,σ,⟨i,iw,r,rr,(read i r iw rr).mp ir,t,tr,v,vr,spl,mark,((gx_winner_shape C win).1.imp (fun (eq:role=z)=>eq ▸ fun _=>Iff.rfl) (fun (eq:role=o)=>eq ▸ fun _=>Iff.rfl)),dec⟩,win⟩

#print axioms gx_witness_code_exists
#print axioms gx_code_counted_family
end UltimateL.RouteCol.LCFD
