import ColumnLCFDTailLexRank
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Literal normalization of the actual lexicographically ordered tail
    rows, with no choice of representatives. -/
theorem tail_lex_transport {R κ Product X B P Q Power:M.Domain}
    (oκ:M.IsOrdinal κ) (prod:M.IsCartesianProduct I Product κ κ) (sub:M.MemberSubset X Product)
    (_bsub:M.MemberSubset B X) (pow:M.IsPowerSetOf Power R)
    (pf:M.IsSetFunctionFromTo I P X Power) (qf:M.IsSetFunctionFromTo I Q X Power)
    (nonempty:∀i V,Rd_entry_d i V Q→∃x,M.mem x V)
    (apart:∀i j,LCTailLex (M:=M) i j→∀A V V',Rd_entry_d i A P→Rd_entry_d i V Q→Rd_entry_d j V' Q→
      ∀x,M.mem x V'→¬M.mem x A∧¬M.mem x V)
    (behind:∀i j,LCTailLex (M:=M) i j→M.mem j B→∀A V,Rd_entry_d j A P→Rd_entry_d i V Q→M.MemberSubset V A):
    ∃τ F B' P' Q',M.IsSetInjectionFromTo I F X τ∧M.IsSetSurjectiveOnto I F X τ∧TailData C R τ B' P' Q'∧
      (∀p q i j,Rd_entry_d p i F→Rd_entry_d q j F→(LCTailLex (M:=M) p q↔M.mem i j))∧
      (∀p i,Rd_entry_d p i F→(M.mem i B'↔M.mem p B))∧
      (∀p i V,Rd_entry_d p i F→(Rd_entry_d i V P'↔Rd_entry_d p V P))∧
      (∀p i V,Rd_entry_d p i F→(Rd_entry_d i V Q'↔Rd_entry_d p V Q)):=by
  obtain ⟨τ,F,ot,fi,fs,rank⟩:=tail_lex_rank C oκ prod sub
  obtainₛ B',br:=⟪i∈τ | ∃p∈B,rd_entry0_sat_l(p,i,F)⟫
  have bRead p i (pi:Rd_entry_d p i F):M.mem i B'↔M.mem p B:=by
    refine (br i).trans ⟨?_,fun pb=>⟨fi.1.output_mem_of_pairMember pi,p,pb,pi⟩⟩
    rintro ⟨_,q,qb,qi⟩
    obtain rfl:=fi.2 p q i pi qi
    exact qb
  obtainₛ (point) P',pf',pr:=⟪i∈τ ↦ V∈Power | ∃p∈X,rd_entry0_sat_l(p,i,F)∧rd_entry0_sat_l(p,V,P)⟫ using I
  case value =>
    intro i it
    obtain ⟨p,px,pi⟩:=fs i it
    obtain ⟨A,ap,pa⟩:=pf.2.2 p px
    refine ⟨A,ap,⟨p,px,pi,pa⟩,?_⟩
    rintro A' ⟨q,qx,qi,qa⟩
    obtain rfl:=fi.2 p q i pi qi
    exact pf.1.2 p A A' pa qa
  have pRead p i V (pi:Rd_entry_d p i F):Rd_entry_d i V P'↔Rd_entry_d p V P:=by
    refine (pr i V).trans ⟨?_,fun pv=>⟨fi.1.output_mem_of_pairMember pi,p,fi.1.input_mem_of_pairMember pi,pi,pv⟩⟩
    rintro ⟨_,q,qx,qi,qv⟩
    obtain rfl:=fi.2 p q i pi qi
    exact qv
  obtainₛ (point) Q',qf',qr:=⟪i∈τ ↦ V∈Power | ∃p∈X,rd_entry0_sat_l(p,i,F)∧rd_entry0_sat_l(p,V,Q)⟫ using I
  case value =>
    intro i it
    obtain ⟨p,px,pi⟩:=fs i it
    obtain ⟨A,ap,pa⟩:=qf.2.2 p px
    refine ⟨A,ap,⟨p,px,pi,pa⟩,?_⟩
    rintro A' ⟨q,qx,qi,qa⟩
    obtain rfl:=fi.2 p q i pi qi
    exact qf.1.2 p A A' pa qa
  have qRead p i V (pi:Rd_entry_d p i F):Rd_entry_d i V Q'↔Rd_entry_d p V Q:=by
    refine (qr i V).trans ⟨?_,fun pv=>⟨fi.1.output_mem_of_pairMember pi,p,fi.1.input_mem_of_pairMember pi,pi,pv⟩⟩
    rintro ⟨_,q,qx,qi,qv⟩
    obtain rfl:=fi.2 p q i pi qi
    exact qv
  refine ⟨τ,F,B',P',Q',fi,fs,⟨ot,fun i ib=>((br i).mp ib).1,pf'.1,pf'.2.1,qf'.1,qf'.2.1,
    fun i V iv=>(pow V).mp (qf'.output_mem_of_pairMember iv),?_,?_,?_⟩,rank,bRead,pRead,qRead⟩
  · intro i V iv
    obtain ⟨p,px,pi⟩:=fs i (qf'.input_mem_of_pairMember iv)
    exact nonempty p V ((qRead p i V pi).mp iv)
  · intro i j ij jt A V V' ip iv jv x xv'
    obtain ⟨p,px,pi⟩:=fs i (ot.transitive j jt i ij)
    obtain ⟨q,qx,qj⟩:=fs j jt
    exact apart p q ((rank p q i j pi qj).mpr ij) A V V' ((pRead p i A pi).mp ip)
      ((qRead p i V pi).mp iv) ((qRead q j V' qj).mp jv) x xv'
  · intro i j ij jb A V jp iv
    have jt:=((br j).mp jb).1
    obtain ⟨p,px,pi⟩:=fs i (ot.transitive j jt i ij)
    obtain ⟨q,qx,qj⟩:=fs j jt
    exact behind p q ((rank p q i j pi qj).mpr ij) ((bRead q j qj).mp jb) A V
      ((pRead q j A qj).mp jp) ((qRead p i V pi).mp iv)

#print axioms tail_lex_transport
end UltimateL.RouteCol.LCFD
