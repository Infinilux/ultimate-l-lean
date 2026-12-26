import ColumnPrunedChildImage
import ColumnPrunedTypedSource

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 6000000

noncomputable def prunedCellFormula : Formula 1 2 := packedCellRead_m (.bound 0) (.bound 1)

theorem pruned_cell_formula_closed:prunedCellFormula.FreeClosed:=packedCellRead_m_freeClosed _ _ rfl rfl

def PrunedCellPay (P x:M.Domain):Prop :=
  Formula.satisfies (⟨fun i=>[P,x].get i,fun _=>P⟩:Env M 2) (vpPay_m prunedCellFormula)

include Z W in
/-- The failure of a bounded code for the original root forces, at
EACH regular λ of the genuine ordinal-diagram inner model, one
specific genuine λ-wide gate. Every first-hit cell there has a
small literal packet from that same inner model and exact truth in
the surrounding AD model. -/
theorem pruned_regular_cell_source (AC:N.Models ZFC)
    {w κ U G C' L' Q cap lam p:N.Domain} {R B E C L:M.Domain}
    (hw:N.IsOmega w) (wlam:N.mem w lam) (reg:N.IsRegularCardinal I lam)
    (capCard:N.IsLimitCardinal I cap) (lamcap:N.MemberSubset lam cap)
    (oκ:N.IsOrdinal κ) (uκ:N.MemberSubset U κ) (pu:N.mem p U)
    (wf:Wf_rel_d (e.map U) E) (gwell:Wf_rel_d (e.map U) (e.map G))
    (words:Fseq_space_d I w w Q) (labs:∀b t,Rd_entry_d b t L'→N.mem t Q)
    (prune:∀b a,Rd_entry_d b a (e.map G)↔M.mem a (e.map U)∧∃x,M.mem x R∧GhFirstBooleanChild Z (e.map U) E C L a b x)
    (transfer:∀x,M.mem x R→∀V,Bsem_d J (e.map U) E C L x V↔
      Bsem_d J (e.map U) (e.map G) (e.map C') (e.map L') x V)
    (root:∀x,M.mem x R→∀V,Bsem_d J (e.map U) E C L x V→(M.mem (e.map p) V↔M.mem x B))
    (noSmall:∀μ P,M.mem μ (e.map cap)→M.MemberSubset P μ→
      (∀x,M.mem x R→(M.mem x B↔PrunedCellPay P x))→False):
    ∃a:N.Domain,N.mem a U∧∀i:N.Domain,N.mem i lam→∃P μ:N.Domain,
      N.mem μ cap∧N.MemberSubset P μ∧
      (∀x,M.mem x R→(PrunedCellPay (e.map P) x↔
        ∃q,ChildIndex Z (e.map U) (e.map G) (e.map a) q (e.map i)∧
          GhFirstBooleanChild Z (e.map U) E C L (e.map a) q x))∧
      ∃x,M.mem x R∧PrunedCellPay (e.map P) x :=by
  have en:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have oκ':M.IsOrdinal (e.map κ):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp oκ
  have uκ':M.MemberSubset (e.map U) (e.map κ):=(image_subset_iff_l e.map e.inj e.full).mpr uκ
  obtain ⟨z,ze,zw⟩:=hw.1.1
  obtain ⟨d,suc,dw⟩:=hw.1.2 z zw
  have dlam: N.mem d lam:=reg.isCardinal.1.transitive w wlam d dw
  have bad:¬∃S,PrunedSmallForest W U G lam p S:=by
    rintro low
    obtainₛ (point) h,hf,hr:=⟪i∈d ↦ q∈U | q=p⟫ using I
    obtain ⟨data⟩:=pruned_prefix_code_exists W AC (C:=C') hw wlam reg capCard lamcap dlam suc.predecessor_mem hf
      (fun i q iq=>((hr i q).mp iq).2.symm ▸ low) words labs
    apply noSmall (e.map data.μ) (e.map data.P) (e.mem.mpr data.ml)
      ((image_subset_iff_l e.map e.inj e.full).mpr data.bound)
    intro x xr
    obtain ⟨V,sv,_⟩:=bsem_exists_unique_l J Z wf C L x
    have rd:=pruned_prefix_image_read Z W e (R:=R) data gwell x xr V ((transfer x xr V).mp sv)
    have last: (∃q,Rd_entry_d (e.map z) q (e.map h)∧M.mem q V∧
          ∀j,M.mem j (e.map z)→∀t,Rd_entry_d j t (e.map h)→¬M.mem t V)↔M.mem (e.map p) V:=by
      constructor
      · rintro ⟨q,zq,qv,_⟩
        obtain ⟨z',q',zq',eq,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full zq
        exact (congrArg e.map ((hr z' q').mp zq').2) ▸ qv
      · intro pv
        refine ⟨e.map p,(en z p h).mp ((hr z p).mpr ⟨suc.predecessor_mem,rfl⟩),pv,?_⟩
        intro j jz
        obtain ⟨j',jz',_⟩:=(e.full z j).mp jz
        exact (ze j' jz').elim
    exact (root x xr V sv).symm.trans (last.symm.trans rd.symm)
  obtain ⟨a,X,T,α,F,au,ch,le,low⟩:=pruned_minimal_wide W AC hw wlam reg oκ uκ
    (bool_wf_down Z W e gwell) pu bad
  have _oa:=ch.2.2.2.1
  refine ⟨a,au,?_⟩
  intro i ilam
  obtain ⟨q,_qX,qi⟩:=ch.2.2.2.2.2.2 i (le i ilam)
  have wide:WideGate W U G i a:=⟨q,X,T,α,F,ch,qi⟩
  obtain ⟨d',h,od',suc',inj,hr⟩:=wide_gate_initial_segment W oκ uκ (reg.isCardinal.1.mem ilam) wide
  have dl:N.mem d' lam:=by
    obtain ⟨m,ml,im⟩:=reg.isLimitOrdinal.2.2 i ilam
    have dm:N.MemberSubset d' m:=fun j jd=>((suc' j).mp jd).elim
      (fun ji=>(reg.isCardinal.1.mem ml).transitive i im j ji)
      (fun eq=>(W.1.eq_of_same_members j i eq).symm ▸ im)
    rcases KP.ordinal_trichotomy_l k od' (reg.isCardinal.1.mem ml) with eq|lt|gt
    · exact eq.symm ▸ ml
    · exact reg.isCardinal.1.transitive m ml d' lt
    · exact (KP.mem_irrefl_d k m (dm m gt)).elim

  have small j t (jt:Rd_entry_d j t h):∃S,PrunedSmallForest W U G lam t S:=by
    have ⟨tu,tg⟩:=child_index_edge W ((hr j t).mp jt).2
    exact low t ((ch.1 t).mpr ⟨tu,tg⟩)
  obtain ⟨data⟩:=pruned_prefix_code_exists W AC (C:=C') hw wlam reg capCard lamcap dl suc'.predecessor_mem
    inj.1 small words labs
  have hr':=pruned_initial_segment_image Z W e oκ' uκ' inj.1 hr
  have od'':M.IsOrdinal (e.map d'):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp od'
  obtain ⟨r,_rd,ir⟩:=inj.1.2.2 i suc'.predecessor_mem
  have ir':Rd_entry_d (e.map i) (e.map r) (e.map h):=(en i r h).mp ir
  have ci:=((hr' _ _).mp ir').2
  have edge:= (child_index_edge Z ci).2
  have law x (xr:M.mem x R):PrunedCellPay (e.map data.P) x↔
      ∃q,ChildIndex Z (e.map U) (e.map G) (e.map a) q (e.map i)∧
        GhFirstBooleanChild Z (e.map U) E C L (e.map a) q x:=by
    obtain ⟨V,sv,_⟩:=bsem_exists_unique_l J Z wf C L x
    have read:=pruned_prefix_image_read Z W e (R:=R) data gwell x xr V ((transfer x xr V).mp sv)
    have sel:=selected_first_hit Z oκ' uκ' wf prune (e.mem.mpr au) od'' hr' sv xr ir'
    refine read.trans ⟨?_,?_⟩
    · rintro ⟨t,it,tv,first⟩
      have eq:(e.map r)=t:=(child_index_laws Z oκ' uκ' ci ((hr' _ _).mp it).2).1.mpr rfl
      exact ⟨e.map r,ci,sel.mpr ⟨eq.symm ▸ tv,first⟩⟩
    · rintro ⟨t,ti,tx⟩
      have eq:(e.map r)=t:=(child_index_laws Z oκ' uκ' ci ti).1.mpr rfl
      obtain ⟨rv,first⟩:=sel.mp (eq.symm ▸ tx)
      exact ⟨e.map r,ir',rv,first⟩
  obtain ⟨_,x,xr,hit⟩:=(prune _ _).mp edge
  exact ⟨data.P,data.μ,data.ml,data.bound,law,x,xr,(law x xr).mpr ⟨_,ci,hit⟩⟩

#print axioms pruned_regular_cell_source
end UltimateL.RouteCol
