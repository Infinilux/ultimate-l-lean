import ColumnZhuPadPair
import YesMetaZFC.Model.Forcing.Order.SubsetSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Intro
universe u
variable {M:Structure.{u}} (C:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l C
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

section
variable (Z₀:M.Models ZF)
local_alias "J"=>kp_pair_l (ZF.modelsKP Z₀)

attribute [local simp] Formula.isUncountableCardinal
set_predicate VpZhuProbePair / vp_zhu_probe_pair_m (w R A lam Y F α p) in M using Z₀,Z₀.1,J :=
  ⟪∃ T S κ P Q,kpair_sat_l(p,T,S)∧α∈κ∧κ∈lam∧Formula.satisfies_isUncountableCardinal_iff(w,κ)∧
    fseq_space_sat_l(w,κ,P)∧co_subset_sat_l(P,Q)∧
    groundPair_sat_l(w,R,A,lam,Y,F,T,S)∧qComplements_sat_l(P,Q,w,Y,F,T,S)⟫
end

/-- The actual collection of all needed bounded probes uses choice in
the genuine ZFC ground, only for one pair per ordinal below lam. The
collected family is a set and both legs have cardinal ≤lam. -/
theorem vp_zhu_collect_probes {w R A lam Y F:M.Domain}
    (_hw:M.IsOmega w) (ol:M.IsOrdinal lam)
    (prod:M.IsCartesianProduct I Y w lam) (space:Fseq_space_d I w Y F)
    (cnt:∃ l:Nat→M.Domain,Function.Surjective l)
    (source:∀ α,M.mem α lam→∃ κ,M.mem α κ∧M.mem κ lam∧M.IsUncountableCardinal I w κ∧
      ∃ P Q,Fseq_space_d I w κ P∧Cond_order_d M P Q P∧
        (∀ a b,Entry_d M a b Q↔M.mem a P∧M.mem b P∧M.MemberSubset b a)∧
      ∃ μ B G T S,M.mem μ lam∧M.IsOrdinal μ∧GroundPair Z w R A μ B G T S∧
        QComplements (M:=M) P Q w B G T S):
    ∃ U V,M.CardinalLessOrEqual I U lam∧M.CardinalLessOrEqual I V lam∧
      (∀ T,M.mem T U→Tree_d F T∧∀x,Fn0_d w w x→(Tp_projection_d I w w Y F T x↔M.mem x A))∧
      (∀ S,M.mem S V→Tree_d F S∧∀x,Fn0_d w w x→(Tp_projection_d I w w Y F S x↔¬M.mem x A))∧
      ∀ α,M.mem α lam→∃ κ P Q T S,M.mem α κ∧M.mem κ lam∧M.IsUncountableCardinal I w κ∧
        Fseq_space_d I w κ P∧Cond_order_d M P Q P∧
        (∀ a b,Entry_d M a b Q↔M.mem a P∧M.mem b P∧M.MemberSubset b a)∧
        M.mem T U∧M.mem S V∧QComplements (M:=M) P Q w Y F T S := by
  obtain ⟨E,pow⟩:=ZF.exists_powerSet Z F
  obtain ⟨D,prodD⟩:=ZF.exists_cartesianProduct Z I E E
  let ρ:Env M 6:=⟨fun i=>[w,R,A,lam,Y,F].get i,fun _=>w⟩
  let ψ:BinarySchema 6:=⟨closedₛ vp_zhu_probe_pair_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest⟩
  have sat α p : ψ.denote ρ α p↔VpZhuProbePair Z w R A lam Y F α p:=by
    simp only [ψ,schema_eval,Definitional.ClosedFormula.erase_of_open,vp_zhu_probe_pair_sat_l Z]
    rfl
  obtain_dep ⟨H,hH,read⟩:=ZFC.uniformize_formula_l I C ψ ρ (X:=lam) (Y:=D) (fun α ha=>by
    obtain ⟨κ,ακ,κl,card,P,Q,ps,O,order,μ,B,G,T,S,ml,om,old,cov⟩:=source α ha
    obtain ⟨T',S',pair,cov'⟩:=vp_zhu_pad_pair C cnt O (ol.transitive.memberSubset ml) old prod space cov
    obtain ⟨p,pairp⟩:=I.total T' S'
    exact ⟨p,(prodD p).mpr ⟨T',(pow T').mpr pair.2.2.2.1.1,S',(pow S').mpr pair.2.2.2.2.1.1,pairp⟩,
      (sat α p).mpr ⟨T',S',κ,P,Q,pairp,ακ,κl,card,ps,order,pair,cov'⟩⟩)
  have read' α p (ap:Rd_entry_d α p H):VpZhuProbePair Z w R A lam Y F α p:=(sat α p).mp (read α p ap)
  obtain ⟨L,l⟩:=tp_left_l I Z prodD
  obtainₛ (point) K,kf,kr:=⟪p∈D ↦ s∈E | ∃ t∈E,kpair0_sat_l(p,t,s)⟫ using I
  case value =>
    intro p hp
    obtain ⟨t,te,s,se,pts⟩:=(prodD p).mp hp
    refine ⟨s,se,⟨t,te,pts⟩,?_⟩
    rintro s' ⟨t',_,pts'⟩
    exact (kpair_injective_l M pts pts').2
  obtain_dep ⟨G,gf,gr⟩:=ZF.fseq_compose_l I Z l.1 hH
  obtain_dep ⟨J,jf,jr⟩:=ZF.fseq_compose_l I Z kf hH
  obtain ⟨U,ur⟩:=ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  obtain ⟨V,vr⟩:=ZF.exists_range_of_setFunction Z I jf.1 jf.2.1
  have left α p T S (ap:Rd_entry_d α p H) (pair:KPair_d M p T S):Rd_entry_d α T G :=
    (gr.2 α T).mpr ⟨p,ap,(l.2 p T).mpr ⟨hH.output_mem_of_pairMember ap,S,pair⟩⟩
  have right α p T S (ap:Rd_entry_d α p H) (pair:KPair_d M p T S):Rd_entry_d α S J := by
    obtain ⟨t,te,s,se,pair'⟩:=(prodD p).mp (hH.output_mem_of_pairMember ap)
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair pair'
    exact (jr.2 α S).mpr ⟨p,ap,(kr p S).mpr ⟨hH.output_mem_of_pairMember ap,T,te,pair⟩⟩
  have bound {K U} (fn:M.IsSetFunctionFromTo I K lam E) (ran:M.IsRangeOf I U K):M.CardinalLessOrEqual I U lam:=by
    have f:M.IsSetFunctionFromTo I K lam U:=⟨fn.1,fn.2.1,fun i hi=>by
      obtain ⟨a,_,ia⟩:=fn.2.2 i hi
      exact ⟨a,(ran a).mpr ⟨i,ia⟩,ia⟩⟩
    obtain ⟨id,hid⟩:=ZF.exists_identityBijection Z I lam
    exact ZF.ordinal_image_bound_l I Z ol ⟨id,hid.1⟩ f (fun a ha=>(ran a).mp ha |>.imp fun i h=>⟨f.input_mem_of_pairMember h,h⟩)
  refine ⟨U,V,bound gf ur,bound jf vr,?_,?_,?_⟩
  · intro T ht
    obtain ⟨α,at'⟩:=(ur T).mp ht
    obtain ⟨p,ap,_⟩:=(gr.2 α T).mp at'
    obtain ⟨T',S,κ,P,Q,pair,ακ,κl,card,ps,order,old,cov⟩:=read' α p ap
    have eq:=gf.1.2 α T T' at' (left α p T' S ap pair)
    exact eq.symm ▸ ⟨old.2.2.2.1,fun x h=>(old.2.2.2.2.2 x h).1⟩
  · intro S hs
    obtain ⟨α,as⟩:=(vr S).mp hs
    obtain ⟨p,ap,_⟩:=(jr.2 α S).mp as
    obtain ⟨T,S',κ,P,Q,pair,ακ,κl,card,ps,order,old,cov⟩:=read' α p ap
    have eq:=jf.1.2 α S S' as (right α p T S' ap pair)
    exact eq.symm ▸ ⟨old.2.2.2.2.1,fun x h=>(old.2.2.2.2.2 x h).2⟩
  · intro α ha
    obtain ⟨p,_,ap⟩:=hH.2.2 α ha
    obtain ⟨T,S,κ,P,Q,pair,ακ,κl,card,ps,order,old,cov⟩:=read' α p ap
    have O:Cond_order_d M P Q P := ⟨fun p hp=>(order p p).mpr ⟨hp,hp,fun _ h=>h⟩,
      fun p q r hp hq hr pq qr=>(order p r).mpr ⟨hp,hr,fun x hx=>((order p q).mp pq).2.2 x (((order q r).mp qr).2.2 x hx)⟩,
      fun p _ pP=>(KP.mem_irrefl_d (ZF.modelsKP Z) P ((order p P).mp pP).2.1).elim⟩
    exact ⟨κ,P,Q,T,S,ακ,κl,card,ps,O,order,(ur T).mpr ⟨α,left α p T S ap pair⟩,(vr S).mpr ⟨α,right α p T S ap pair⟩,cov⟩
#print axioms vp_zhu_collect_probes
end UltimateL.RouteCol
