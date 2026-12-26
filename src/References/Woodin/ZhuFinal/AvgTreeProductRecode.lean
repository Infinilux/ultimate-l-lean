import AvgTreeActualUnion

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

/-- Literal injection of the actual tag product into an ordinal, no Θ
    bound or regularity assumption and no appeal to choice. -/
theorem avg_ordinal_product_injection {α Γ PX:M.Domain}
    (oa:M.IsOrdinal α)(ord:M.IsOrdinal Γ)(px:M.IsCartesianProduct J PX α Γ):
    ∃Ω f,M.IsOrdinal Ω∧M.IsSetInjectionFromTo J f PX Ω:=by
  obtainₛ A,ar,F,ff,fr:=⟪p∈PX ↦ c| AvgTagCode(p,c)⟫ using J
  case total=>
    intro p pp
    obtain ⟨a,aw,b,bΓ,ab⟩:=(px p).mp pp
    obtain ⟨c,cc⟩:=oc_pair_exists_l J Z (oa.mem aw) (ord.mem bΓ)
    exact ⟨c,a,b,ab,cc⟩
  case unique=>
    intro p pp c d h k
    obtain ⟨a,b,hp,cc⟩:=h
    obtain ⟨a',b',kp,dd⟩:=k
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M hp kp
    exact oc_pair_unique_l J Z cc dd
  have ao : ∀p c,Rd_entry_d p c F→M.IsOrdinal c:=by
    intro p c pc
    obtain ⟨_,a,b,h,cc⟩:=(fr p c).mp pc
    exact (oc_pair_types_l J Z cc).2.2
  obtain ⟨Λ,oΛ,bd⟩:=KPi.ordinal_bound_l (ZF.models_kpi_l Z) A
  obtain ⟨Ω,oΩ,suc⟩:=KP.ordinal_successor_l K oΛ
  have small : ∀p c,Rd_entry_d p c F→M.mem c Ω:=by
    intro p c pc
    rcases KP.ordinal_trichotomy_l K (ao p c pc) oΛ with eq|lt|gt
    · exact eq.symm▸suc.predecessor_mem
    · exact (suc c).mpr (.inl lt)
    · exact (KP.mem_irrefl_d K Λ (bd c (ff.output_mem_of_pairMember pc) Λ gt oΛ)).elim
  refine ⟨Ω,F,oΩ,⟨⟨ff.1,ff.2.1,fun p pp=>by
    obtain ⟨c,_,pc⟩:=ff.2.2 p pp
    exact ⟨c,small p c pc,pc⟩⟩,?_⟩⟩
  intro p q c pc qc
  obtain ⟨_,a,b,ab,cc⟩:=(fr p c).mp pc
  obtain ⟨_,a',b',ab',cc'⟩:=(fr q c).mp qc
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z cc cc'
  exact kpair_unique_l M Z.1 ab ab'

set_predicate AvgRecodedRow / avgRecodedRow_m (G s g F V) in M using J,Z.1 :=
  ⟪∀p,p∈V↔p∈F∧∃T,rd_entry0_sat_l(s,T,G)∧∃q∈T,fseq_recode_sat_l(g,q,p)⟫

/-- Actual simultaneous recoding of every row in a set-indexed family,
    with nonordinal wellorderable alphabet α×β. No selection of row
    representatives, and exact projection of every literal real. -/
theorem avg_recode_product_family {w α β Γ Y W I P G:M.Domain}
    (hw:M.IsOmega w)(oa:M.IsOrdinal α)(ob:M.IsOrdinal β)
    (pr:M.IsCartesianProduct J Γ α β)(yp:M.IsCartesianProduct J Y w Γ)
    (ws:Fseq_space_d J w Y W)(gf:M.IsSetFunctionFromTo J G I P)
    (rows:∀s T,Rd_entry_d s T G→Tree_d W T):
    ∃Λ Q FW B H,M.IsOrdinal Λ∧M.IsCartesianProduct J Q w Λ∧
      Fseq_space_d J w Q FW∧M.IsSetFunctionFromTo J H I B∧
      (∀s T V,Rd_entry_d s T G→Rd_entry_d s V H→Tree_d FW V∧
        ∀x,Tp_projection_d J w w Q FW V x↔Tp_projection_d J w w Y W T x):=by
  obtain ⟨Λ,i,ord,inj⟩:=avg_ordinal_product_injection Z oa ob pr
  obtain ⟨Q,qp⟩:=ZF.exists_cartesianProduct Z J w Λ
  obtain ⟨FW,fs⟩:=ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨g,coord⟩:=exists_coord_inj Z yp qp inj
  have exists_row s (ss:M.mem s I):∃V,AvgRecodedRow Z G s g FW V∧Tree_d FW V∧
      ∀T,Rd_entry_d s T G→∀x,Tp_projection_d J w w Q FW V x↔
        Tp_projection_d J w w Y W T x:=by
    obtain ⟨T,_,st⟩:=gf.2.2 s ss
    obtain ⟨V,vt,vr,read⟩:=recode_tree_of_inj Z hw coord ws fs (rows s T st)
    refine ⟨V,?_,vt,?_⟩
    · intro p
      refine (vr p).trans ⟨?_,?_⟩
      · rintro ⟨pf,q,qt,rec⟩
        exact ⟨pf,T,st,q,qt,rec⟩
      · rintro ⟨pf,U,su,q,qu,rec⟩
        exact ⟨pf,q,(gf.1.2 s U T su st) ▸ qu,rec⟩
    · intro U su x
      exact (gf.1.2 s T U st su) ▸ read x
  obtainₛ B,br,H,hf,hr:=⟪s∈I ↦ V| AvgRecodedRow(G,s,g,FW,V)⟫ using J
  case unique=>
    intro s ss V V' a b
    exact Z.1.eq_of_same_members V V' (fun p=>(a p).trans (b p).symm)
  refine ⟨Λ,Q,FW,B,H,ord,qp,fs,hf,?_⟩
  intro s T V st sv
  obtain ⟨ss,a⟩:=(hr s V).mp sv
  obtain ⟨V',b,vt,read⟩:=exists_row s ss
  have eq:=Z.1.eq_of_same_members V' V (fun p=>(b p).trans (a p).symm)
  exact eq ▸ ⟨vt,read T st⟩

#print axioms avg_ordinal_product_injection
#print axioms avg_recode_product_family
end UltimateL.RouteCol.AvgTree
