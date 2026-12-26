import UBDerivedPureSignActualRows
import ColumnNoNewCountedSubsets
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate VpTraceRestriction / vp_trace_restriction_m (d A B) in M :=
  ⟪∀x∈d,x∈B↔x∈A⟫
noncomputable def vpTraceRestrictionFormula:Formula 1 3:=vp_trace_restriction_m (.bound 0) (.bound 1) (.bound 2)
theorem vpTraceRestrictionFormula_closed:vpTraceRestrictionFormula.FreeClosed:=vp_trace_restriction_m_freeClosed _ _ _ rfl rfl rfl

include Z in
/-- The entire trace of the fixed name on one actual old counted
domain is decided by one actual condition. No choice over its
elements is performed in the Prikry extension. -/
theorem vp_counted_trace_condition {w F X U P L b τ r d:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d I w)(space:Fseq_space_d I w X F)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(rg:G r)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀a,Gval_d M P L P G a (e.map a))
    {B:(extension_l M Z P L P G).Domain}(bv:Qval_d M P L P G τ B)
    (small:M.CardinalLessOrEqual I d w):
    ∃A p,M.MemberSubset A d∧G p∧Below_d M P L P p r∧
      (∀x,M.mem x d→((extension_l M Z P L P G).mem (e.map x) B↔M.mem x A))∧
      ∀H,(hg:Generic_d M P L P H)→H p→∀k:FullMap M (extension_l M Z P L P H),
        (∀c,Gval_d M P L P H c (k.map c))→∀B',Qval_d M P L P H τ B'→
        ∀x,M.mem x d→((extension_l M Z P L P H).mem (k.map x) B'↔M.mem x A):=by
  let ZE:=preserves_zf_l O Z gen
  let D:=e.map d
  obtainₛ A',ar:=⟪x∈D | x∈B⟫
  have no:=no_new_subsets_ground_map Z hw dc space ult cc O gen pc order bg e
    (fun a t ck=>vp_checked_value Z O gen bg e ground ck)
  obtain ⟨A,sub,ae⟩:=no_new_counted_subsets Z ZE e no small A' (fun x xa=>((ar x).mp xa).1)
  have read x (xd:(extension_l M Z P L P G).mem x (e.map d)):
      (extension_l M Z P L P G).mem x B↔(extension_l M Z P L P G).mem x (e.map A):=
    ⟨fun xb=>ae.symm ▸ (ar x).mpr ⟨xd,xb⟩,fun xa=>((ar x).mp (ae ▸ xa)).2⟩
  obtain ⟨nd,dc',dn,_⟩:=zf_check_l M Z bp d
  obtain ⟨na,ac,an,_⟩:=zf_check_l M Z bp A
  let ρ:Env M 3:=⟨fun i=>[nd,na,τ].get i,fun _=>b⟩
  let η:Env (extension_l M Z P L P G) 3:=⟨fun i=>[e.map d,e.map A,B].get i,fun _=>B⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=Fin.cases (vp_checked_value Z O gen bg e ground dc')
    (Fin.cases (vp_checked_value Z O gen bg e ground ac) (Fin.cases bv (fun i=>i.elim0))) i
  have sat:Formula.satisfies η vpTraceRestrictionFormula:=(vp_trace_restriction_sat_l η (.bound 0) (.bound 1) (.bound 2)).mpr read
  obtain ⟨p,pg,pf⟩:=(forcing_closed_truth_l Z O gen vpTraceRestrictionFormula vpTraceRestrictionFormula_closed ρ η vals).mpr sat
  obtain ⟨q,qg,qp,qr⟩:=gen.directed p r pg rg
  have qq:=gen.proper q qg
  have names i:Name_d M P (ρ.bound i):=Fin.cases dn (Fin.cases an (Fin.cases (qval_name_l bv) (fun i=>i.elim0))) i
  have qf:=(forces_closed_regular_l O Z vpTraceRestrictionFormula vpTraceRestrictionFormula_closed ρ names).1 p q
    (gen.proper p pg).1 ⟨qq.1,qq.2,qp⟩ pf
  refine ⟨A,q,sub,qg,⟨qq.1,qq.2,qr⟩,fun x xd=>(read (e.map x) (e.mem.mpr xd)).trans e.mem,?_⟩
  intro H hg hq k kg B' bv' x xd
  have bg':H b:=hg.upward q b hq bp (top q qq.1)
  let ξ:Env (extension_l M Z P L P H) 3:=⟨fun i=>[k.map d,k.map A,B'].get i,fun _=>B'⟩
  have vals' i:Qval_d M P L P H (ρ.bound i) (ξ.bound i):=Fin.cases (vp_checked_value Z O hg bg' k kg dc')
    (Fin.cases (vp_checked_value Z O hg bg' k kg ac) (Fin.cases bv' (fun i=>i.elim0))) i
  have h:VpTraceRestriction (M:=extension_l M Z P L P H) (k.map d) (k.map A) B':=
    (vp_trace_restriction_sat_l ξ (.bound 0) (.bound 1) (.bound 2)).mp
    ((forcing_closed_truth_l Z O hg vpTraceRestrictionFormula vpTraceRestrictionFormula_closed ρ ξ vals').mp ⟨q,hq,qf⟩)
  exact (h (k.map x) (k.mem.mpr xd)).trans k.mem

#print axioms vp_counted_trace_condition
end UltimateL.HODSeat.RelativeDegree.Vopenka
