import ColumnZhuStandardSourceBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W S Y:Structure.{0}}(Z:W.Models ZF)(ZS:S.Models ZF)(ZY:Y.Models ZF)
local_alias "KW" => ZF.modelsKP Z
local_alias "I" => kp_pair_l KW
local_alias "KS" => ZF.modelsKP ZS
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

include ZY in
/-- Full maps agreeing on checked ground values agree on an arbitrary
subset of a checked set. This is a literal membership proof; neither
arbitrary non-well-founded ambient isomorphism rigidity nor agreement
on all extension objects is assumed. -/
theorem zhu_checked_subset_agreement (j:FullMap W S)(f g:FullMap S Y)
    (agree:∀a,f.map (j.map a)=g.map (j.map a))
    {A:W.Domain}{x:S.Domain}(sub:S.MemberSubset x (j.map A)):f.map x=g.map x:=by
  apply ZY.1.eq_of_same_members
  intro u
  constructor
  · intro uf
    obtain ⟨a,ax,rfl⟩:=(f.full x u).mp uf
    obtain ⟨b,ba,rfl⟩:=(j.full A a).mp (sub a ax)
    exact (agree b).symm ▸ g.mem.mpr ax
  · intro ug
    obtain ⟨a,ax,rfl⟩:=(g.full x u).mp ug
    obtain ⟨b,ba,rfl⟩:=(j.full A a).mp (sub a ax)
    exact (agree b) ▸ f.mem.mpr ax

include ZS in
/-- Enough literal coherence for the actual born stage: the source
packet's new reals are checked-natural-pair subsets, p0 is a subset
of the checked finite-word set, and β0 is a checked ordinal.
Thus the residual tail factor need preserve ONLY actual ORIGINAL
ground checks. All born query fields and the whole seven-slot
source are then uniquely preserved. -/
theorem zhu_born_checked_agreement (j:FullMap W S)(f g:FullMap S Y)
    (agree:∀a,f.map (j.map a)=g.map (j.map a))
    (jall:∀a,S.IsOrdinal a→∃b,j.map b=a)
    {w code:W.Domain}(p:ZhuInitialGroundPins Z w code)
    (a:Fin 18→S.Domain){deck source0 β root:S.Domain}
    (dp:Rt_tuple_d a deck)
    (sp:Rt_tuple_d (fun i:Fin 7=>[deck,j.map code,j.map p.z,j.map p.cert.lam,j.map p.cert.P,j.map p.cert.Q,β].get i) source0)
    (first:∀i:Fin 14,a ⟨i.val,by omega⟩=j.map (p.fields Z i))
    (v:Fin 30→Y.Domain){R source:Y.Domain}
    (read:ZhuGTGSourceInnerRead ZY v R source)
    (ae:∀i,f.map (a i)=v ⟨i.val,by omega⟩)
    (xr:Y.mem (v 15) R)(fr:Y.mem (v 16) R)(gr:Y.mem (v 17) R)
    (rootR:Y.mem (f.map root) R)
    (ord:S.IsOrdinal β):
    (∀i,f.map (a i)=g.map (a i))∧f.map deck=g.map deck∧
      f.map source0=g.map source0∧f.map β=g.map β∧f.map root=g.map root:=by
  have first0:a 0=j.map w:=first 0
  have first3:a 3=j.map p.F:=first 3
  have we:f.map (j.map w)=v 0:=(congrArg f.map first0).symm.trans (ae 0)
  let real:=read.2.2.2.2.2.2.2.2.2
  obtain ⟨B,Bp⟩:=ZF.exists_cartesianProduct Z I w w
  have prod:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) j.map j.inj j.full Bp
  have realSub {x:S.Domain}(xr:Y.mem (f.map x) R):S.MemberSubset x (j.map B):=by
    have rf:Fn0_d (f.map (j.map w)) (f.map (j.map w)) (f.map x):=we.symm ▸ real.1 _ xr
    have sf:Fn0_d (j.map w) (j.map w) x:=(image_fn0_weak_iff_l KS ZY.1 f.map f.inj f.full).mpr rf
    exact fun p hp=>(prod p).mpr (sf.1 p hp)
  have pSub:S.MemberSubset (a 14) (j.map p.F):=by
    have tr:=read.2.2.2.1
    have law:=tr.2.2.2.2.2.1
    have pq:Y.mem (v 14) (v 25):=tr.2.2.2.2.2.2.2.2.1
    have sub:Y.MemberSubset (v 14) (v 3):=((law.1 _).mp pq).1.1.1
    have im:Y.MemberSubset (f.map (a 14)) (f.map (j.map p.F)):=(ae 14).symm ▸ first3 ▸ (ae 3).symm ▸ sub
    exact (image_subset_iff_l f.map f.inj f.full).mp im
  have as (i:Fin 18):f.map (a i)=g.map (a i):=by
    by_cases h:i.val<14
    · have eq:a i=j.map (p.fields Z ⟨i.val,h⟩):=first ⟨i.val,h⟩
      exact eq.symm ▸ agree (p.fields Z ⟨i.val,h⟩)
    · have cs:i=14∨i=15∨i=16∨i=17:=by omega
      rcases cs with rfl|rfl|rfl|rfl
      · exact zhu_checked_subset_agreement ZY j f g agree pSub
      · exact zhu_checked_subset_agreement ZY j f g agree (realSub ((ae 15).symm ▸ xr))
      · exact zhu_checked_subset_agreement ZY j f g agree (realSub ((ae 16).symm ▸ fr))
      · exact zhu_checked_subset_agreement ZY j f g agree (realSub ((ae 17).symm ▸ gr))
  have deckEq:f.map deck=g.map deck:=rt_tuple_unique_l ZY.1
    ((funext as) ▸ zhu_trace_tuple_image f dp) (zhu_trace_tuple_image g dp)
  obtain ⟨b,be⟩:=jall β ord
  have βEq:f.map β=g.map β:=be ▸ agree b
  have seq:(fun i:Fin 7=>f.map ([deck,j.map code,j.map p.z,j.map p.cert.lam,j.map p.cert.P,j.map p.cert.Q,β].get i))=
      (fun i:Fin 7=>g.map ([deck,j.map code,j.map p.z,j.map p.cert.lam,j.map p.cert.P,j.map p.cert.Q,β].get i)):=
    funext (Fin.cases deckEq (Fin.cases (agree code) (Fin.cases (agree p.z) (Fin.cases (agree p.cert.lam)
      (Fin.cases (agree p.cert.P) (Fin.cases (agree p.cert.Q) (Fin.cases βEq (fun i=>i.elim0))))))))
  have sourceEq:f.map source0=g.map source0:=rt_tuple_unique_l ZY.1
    (seq ▸ zhu_trace_tuple_image f sp) (zhu_trace_tuple_image g sp)
  have rootEq:f.map root=g.map root:=zhu_checked_subset_agreement ZY j f g agree (realSub rootR)
  exact ⟨as,deckEq,sourceEq,βEq,rootEq⟩

#print axioms zhu_checked_subset_agreement
#print axioms zhu_born_checked_agreement
end UltimateL.RouteCol
