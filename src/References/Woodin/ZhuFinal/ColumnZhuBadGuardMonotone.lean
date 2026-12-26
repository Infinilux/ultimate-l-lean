import ColumnZhuBadGuardSupply
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

theorem zhu_entry_mono {a b i v:M.Domain}(sub:M.MemberSubset a b)(iv:Rd_entry_d i v a):
    Rd_entry_d i v b:=by
  obtain ⟨p,pi,pa⟩:=iv
  exact ⟨p,pi,sub p pa⟩

include Z in
theorem zhu_target_mono {NP one e e' full marker i:M.Domain}(sub:M.MemberSubset e e')
    (t:ZhuBadTarget Z NP one e full marker i):ZhuBadTarget Z NP one e' full marker i:=by
  refine ⟨zhu_diag_active_mono Z sub t.1,?_⟩
  rcases t.2 with h|⟨ne,k,ik,ko⟩
  · exact .inl h
  · exact .inr ⟨ne,k,ik,zhu_entry_mono sub ko⟩

include Z in
theorem zhu_bad_guard_down {NP one full marker d e f g r s d' e' f' g' r' s':M.Domain}
    (dd:M.MemberSubset d d')(ee:M.MemberSubset e e')(ff:M.MemberSubset f f')
    (gg:M.MemberSubset g g')(rr:M.MemberSubset r r')(ss:M.MemberSubset s s')
    (guard:ZhuBadFiniteGuard Z NP one d' e' full marker f' g' r' s'):
    ZhuBadFiniteGuard Z NP one d e full marker f g r s:=by
  obtain ⟨act,cut,linv,ract,rinv,ord,mk,rt⟩:=guard
  exact ⟨
    fun i j k c ia ij jk kc=>act i j k c (zhu_diag_active_mono Z dd ia) (zhu_entry_mono ff ij) jk (zhu_entry_mono ee kc),
    fun i j k c ia ij jm kc=>cut i j k c (zhu_diag_active_mono Z dd ia) (zhu_entry_mono ff ij) jm (zhu_entry_mono ee kc),
    fun i j k ia ij jk=>linv i j k (zhu_diag_active_mono Z dd ia) (zhu_entry_mono ff ij) (zhu_entry_mono gg jk),
    fun j i k c jt ji ik kc=>ract j i k c (zhu_target_mono Z ee jt) (zhu_entry_mono gg ji) ik (zhu_entry_mono dd kc),
    fun j i k jt ji ik=>rinv j i k (zhu_target_mono Z ee jt) (zhu_entry_mono gg ji) (zhu_entry_mono ff ik),
    fun i j p q k l c v ia ja ip jq ijk pql kc lv=>ord i j p q k l c v
      (zhu_diag_active_mono Z dd ia) (zhu_diag_active_mono Z dd ja) (zhu_entry_mono ff ip) (zhu_entry_mono ff jq)
      ijk pql (zhu_entry_mono dd kc) (zhu_entry_mono ee lv),
    fun k c mk' kc=>mk k c mk' (zhu_entry_mono ee kc),
    fun i c v ic iv=>rt i c v (zhu_entry_mono rr ic) (zhu_entry_mono ss iv)⟩

include Z in
theorem zhu_omega_list_upper {w:M.Domain}(hw:M.IsOmega w)
    (L:List M.Domain)(law:∀i∈L,M.mem i w):
    ∃n,M.mem n w∧∀i∈L,M.mem i n:=by
  induction L with
  | nil =>
    obtain ⟨o,oe,ow⟩:=hw.1.1
    exact ⟨o,ow,fun i h=>(List.not_mem_nil h).elim⟩
  | cons a L ih =>
    have aw:=law a (.head _)
    obtain ⟨m,mw,bound⟩:=ih (fun i il=>law i (.tail _ il))
    obtain ⟨n,nw,an,mn⟩:=zhu_omega_pair_upper Z hw aw mw
    exact ⟨n,nw,fun i hi=>(List.mem_cons.mp hi).elim (fun eq=>eq.symm▸an)
      (fun il=>((hw.isOrdinal K).mem nw).transitive m mn i (bound i il))⟩

include Z in
theorem zhu_diag_local_support {w NP one d i:M.Domain}
    (df:M.IsSetFunctionFromTo J d w w)(ia:ZhuDiagActive Z NP one d i):
    ∃L:List M.Domain,(∀k∈L,M.mem k w)∧∀n p,M.IsSetFunctionFromTo J p n w→M.MemberSubset p d→
      (∀k∈L,M.mem k n)→ZhuDiagActive Z NP one p i:=by
  obtain ⟨k,ik,ko⟩:=ia
  refine ⟨List.singleton k,?_,?_⟩
  · intro j jl
    exact (List.mem_singleton.mp jl).symm▸df.input_mem_of_pairMember ko
  · intro n p pf sub bound
    exact ⟨k,ik,zhu_subfunction_entry Z pf df sub (bound k (.head _)) ko⟩

include Z in
theorem zhu_target_local_support {w NP one e full marker j:M.Domain}
    (ef:M.IsSetFunctionFromTo J e w w)(jt:ZhuBadTarget Z NP one e full marker j):
    ∃L:List M.Domain,(∀k∈L,M.mem k w)∧∀n p,M.IsSetFunctionFromTo J p n w→M.MemberSubset p e→
      (∀k∈L,M.mem k n)→ZhuBadTarget Z NP one p full marker j:=by
  obtain ⟨L,ty,act⟩:=zhu_diag_local_support Z ef jt.1
  rcases jt.2 with eq|⟨ne,k,jk,ko⟩
  · exact ⟨L,ty,fun n p pf sub bound=>⟨act n p pf sub bound,.inl eq⟩⟩
  · refine ⟨k::L,?_,?_⟩
    · intro i il
      exact (List.mem_cons.mp il).elim (fun eq=>eq.symm▸ef.input_mem_of_pairMember ko) (ty i)
    · intro n p pf sub bound
      exact ⟨act n p pf sub (fun i il=>bound i (.tail _ il)),
        .inr ⟨ne,k,jk,zhu_subfunction_entry Z pf ef sub (bound k (.head _)) ko⟩⟩

#print axioms zhu_bad_guard_down
#print axioms zhu_omega_list_upper
#print axioms zhu_target_local_support
end UltimateL.RouteCol
