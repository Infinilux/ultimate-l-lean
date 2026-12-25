import UltimateL_WoodinIssue30Digits
/-!
# Issue 30: finish the actual ground chart

Prefix closure here is a statement solely about finite typed
S-nodes. No completed stream or comparison is part of the closure
assumption. A cofinal column gives a node of every internal length.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Closed / issue30Closed_m (w S) in M :=
  ⟪∀ m ∈ w, ∀ s ∈ S, Issue30Level(m,s) → ∀ n ∈ m,
      ∃ t ∈ S, Issue30Level(n,t) ∧ Issue30Extends(n,t,s)⟫

theorem issue30_sub_cut {n m t s h : M.Domain} (ft : Structure.IsSetFunction I t)
    (dt : Structure.IsDomainOf I n t) (sub : M.MemberSubset t s)
    (big : Structure.IsRestrictionOf I s h m) (fh : Structure.IsSetFunction I h) :
    Structure.IsRestrictionOf I t h n := by
  refine ⟨ft.1,fun i z => ?_⟩
  have hit (y) (iy : Entry_d M i y t) : Entry_d M i y h :=
    ((big.2 i y).mp (issue30_entry_sub sub iy)).2
  constructor
  · exact fun iz => ⟨(dt i).mpr ⟨z,iz⟩,hit z iz⟩
  · rintro ⟨ni,iz⟩
    obtain ⟨y,iy⟩ := (dt i).mp ni
    obtain rfl := fh.2 _ _ _ iz (hit y iy)
    exact iy

set_option maxHeartbeats 900000 in
theorem issue30_reduce_node {w S h A R F u n m t s : M.Domain}
    (typed : Issue30Typed Z w S) (nw : M.mem n w) (ts : M.mem t S)
    (lev : Issue30Level (M:=M) n t) (sub : M.MemberSubset n m)
    (step : Issue30Extends (M:=M) n t s)
    (fh : Structure.IsSetFunction I h) (fu : Structure.IsSetFunction I u)
    (frame : Issue30Frame Z w A R F)
    (big : Issue30Node Z h A R F u m s) : Issue30Node Z h A R F u n t := by
  obtain ⟨x,r,J,W,V,y,q,B,T,D,pack,right,xy,rq,jb,wt,vd⟩ := step
  obtain ⟨fx,fr,dr,_,bound,wr,ends,_,_,_,fv,dv,labels⟩ :=
    typed t ts n nw x r J W V pack (issue30_level_read lev pack)
  obtain ⟨a,b,c,y',q',B',T',D',p₁,p₂,p₃,p₄,cy,cq,ba,_,tr,_,dd,df⟩ := big
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj right
    (show Issue30Pack (M:=M) s y' q' B' T' D' from ⟨a,b,c,p₁,p₂,p₃,p₄⟩)
  obtain ⟨a',b',c',k₁,k₂,k₃,k₄⟩ := pack
  refine ⟨a',b',c',x,r,J,W,V,k₁,k₂,k₃,k₄,issue30_sub_cut Z fx.1 fx.2.1 xy cy fh,
    issue30_sub_cut Z fr dr rq cq fu,?_,wr,?_,fv,dv,?_⟩
  · intro i
    constructor
    · intro ij
      have ni := bound i ij
      exact ⟨ni,((ba i).mp ((jb i ni).mp ij)).2⟩
    · rintro ⟨ni,ia⟩
      exact (jb i ni).mpr ((ba i).mpr ⟨sub i ni,ia⟩)
  · intro i j
    constructor
    · intro ij
      obtain ⟨ii,jj⟩ := ends _ _ ij
      exact ⟨ii,jj,((tr i j).mp ((wt i (bound i ii) j (bound j jj)).mp ij)).2.2⟩
    · rintro ⟨ii,jj,ij⟩
      have ni := bound i ii
      have nj := bound j jj
      exact (wt i ni j nj).mpr ((tr i j).mpr ⟨(jb i ni).mp ii,(jb j nj).mp jj,ij⟩)
  · intro i v iv
    have ij := (dv i).mpr ⟨v,iv⟩
    have ni := bound i ij
    obtain ⟨d,id'⟩ := (dd i).mp ((jb i ni).mp ij)
    obtain ⟨z,iz,dz⟩ := df _ _ id'
    have fv' := labels _ _ iv
    have fz := frame.2.2.2.2.2.2.2.2 _ _ iz
    exact ⟨z,iz,issue30_sub_cut Z fv'.1 fv'.2.1 (vd _ ni v d iv id') dz fz.1⟩

set_option maxHeartbeats 900000 in
theorem issue30_complete_column {w L S H : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (closed : Issue30Closed (M:=M) w S)
    (C : Issue30Column Z w S H) :
    ∃ h A R F u, Structure.IsSetFunctionFromTo I h w w ∧ Issue30Chart Z S w h A R F ∧
      ∀ n t, Entry_d M n t H → Issue30Node Z h A R F u n t := by
  obtain ⟨h,fh,realcut⟩ := issue30_real_word Z C hw space
  obtain ⟨u,fu,du,ord,ordcut⟩ := issue30_ord_word Z C hw
  obtain ⟨A,act⟩ := issue30_act_set Z hw C
  obtain ⟨R,links⟩ := issue30_link_set Z hw C act
  obtain ⟨F,ff,df,table⟩ := issue30_table Z hw space C act
  have frame : Issue30Frame Z w A R F :=
    ⟨act.bound,links.rel,links.bound,links.irref,links.linear,links.trans,ff,df,
      fun i z iz => (table _ _ iz).1⟩
  have cut n t (nt : Entry_d M n t H) : Issue30Node Z h A R F u n t := by
    obtain ⟨_,_,x,r,J,W,V,pack,_⟩ := C.member _ _ nt
    have row : Issue30Slice (M:=M) H n x r J W V := ⟨t,nt,pack⟩
    obtain ⟨_,_,_,_,_,_,rel,_,_,_,_,fv,dv,_⟩ := issue30_slice_info Z C row
    obtain ⟨a,b,c,k₁,k₂,k₃,k₄⟩ := pack
    have aa := act.law _ _ _ _ _ _ row
    refine ⟨a,b,c,x,r,J,W,V,k₁,k₂,k₃,k₄,realcut _ _ _ _ _ _ row,ordcut _ _ _ _ _ _ row,
      aa,rel,links.law _ _ _ _ _ _ row,fv,dv,?_⟩
    intro i v iv
    obtain ⟨z,iz⟩ := (df i).mp (((aa i).mp ((dv i).mpr ⟨v,iv⟩)).2)
    exact ⟨z,iz,(table i z iz).2 _ _ _ _ _ _ row v iv⟩
  refine ⟨h,A,R,F,u,fh,⟨frame,u,fu,du,ord,?_⟩,cut⟩
  intro n nw
  obtain ⟨m,s,nm,ms⟩ := C.high n nw
  obtain ⟨mw,ss,lev⟩ := C.member _ _ ms
  obtain ⟨t,ts,nt,step⟩ := closed m mw s ss lev n nm
  exact ⟨t,ts,issue30_reduce_node Z C.typed nw ts nt
    (((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive n nm) step fh.1 fu frame (cut m s ms)⟩

#print axioms issue30_reduce_node
#print axioms issue30_complete_column
end UltimateL.Intro.WeakCollapse
