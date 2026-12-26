import ColumnZhuReverseSmallTrace
import ColumnZhuBornStagePair
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

set_predicate ZhuActualProduct / zhu_actual_product_m (A B P) in M :=
  ⟪(∀p∈P,∃a∈A,∃b∈B,kpair0_sat_l(p,a,b))∧
    (∀a∈A,∀b∈B,∃p∈P,kpair0_sat_l(p,a,b))⟫

theorem zhu_actual_product_delta {n}(A B P:Term n):(zhu_actual_product_m A B P).IsDelta0:=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

include CM in
theorem zhu_actual_product_iff {A B P:M.Domain}:
    ZhuActualProduct A B P↔M.IsCartesianProduct I P A B:=by
  constructor
  · rintro ⟨sub,onto⟩ p
    refine ⟨sub p,?_⟩
    rintro ⟨a,aa,b,bb,ab⟩
    obtain ⟨q,qp,pair⟩:=onto a aa b bb
    exact kpair_unique_l M Z.1 pair ab ▸ qp
  · intro prod
    exact ⟨fun p pp=>(prod p).mp pp,fun a aa b bb=>by
      obtain ⟨p,pair⟩:=I.total a b
      exact ⟨p,(prod p).mpr ⟨a,aa,b,bb,pair⟩,pair⟩⟩

variable {w η C A : M.Domain} {Φ : List Lr_formula}

include CM in
/-- Recover a literal product in the same collapsed old hull, using
only the bounded product formula and the true H_χ witness. -/
theorem zhu_captured_product
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {a b a0 b0:M.Domain}(ae:Rd_entry_d a a0 S.F0)(be:Rd_entry_d b b0 S.F0):
    ∃P P0,Rd_entry_d P P0 S.F0∧M.IsCartesianProduct I P a b∧M.IsCartesianProduct I P0 a0 b0:=by
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct Z I a b
  have ax: M.mem a S.X:=(S.F0iso.function.bound_l ae).1
  have bx: M.mem b S.X:=(S.F0iso.function.bound_l be).1
  have aH:=S.sub.subset a ax
  have bH:=S.sub.subset b bx
  have pH:=ZF.h_product_limit_l Z hw S.reg.isLimitOrdinal S.above S.hereditary aH bH prod
  let φ:Delta0UnarySchema 2:={
    code:=closedₛ zhu_actual_product_m (.bound 1) (.bound 2) .newest
    delta0:=deltaₛ zhu_actual_product_delta ..}
  let ρ:Env M 2:=⟨fun i=>[a,b].get i,fun _=>a⟩
  have read p:φ.denote ρ p↔ZhuActualProduct a b p:=by
    simp only [φ,schema_eval,zhu_actual_product_sat_l Z.1];rfl
  obtain ⟨Q,qX,qh⟩:=mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem φ ρ (Fin.cases ax (Fin.cases bx fun i=>i.elim0)) pH
    ((read P).mpr ((zhu_actual_product_iff CM).mpr prod))
  obtain ⟨Q0,qW,qe⟩:=S.F0iso.function.2.1 Q qX
  have qprod: M.IsCartesianProduct I Q a b:=(zhu_actual_product_iff CM).mp ((read Q).mp qh)
  let ξ:Env M 3:=⟨fun i=>[a,b,Q].get i,fun _=>a⟩
  let ζ:Env M 3:=⟨fun i=>[a0,b0,Q0].get i,fun _=>a0⟩
  let ψ:=zhu_actual_product_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have truth:=zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso ψ (by decide) (zhu_actual_product_delta ..) ξ ζ
    (Fin.cases ae (Fin.cases be (Fin.cases qe fun i=>i.elim0))) ⟨⟨w,S.omegaIn⟩⟩
  have out:ZhuActualProduct a0 b0 Q0:=(zhu_actual_product_sat_l Z.1 ζ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
    (truth.mp ((zhu_actual_product_sat_l Z.1 ξ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr ((read Q).mp qh)))
  exact ⟨Q,Q0,qe,qprod,(zhu_actual_product_iff CM).mp out⟩

include CM in
/-- A true bounded finite-support prefix and its whole condition set
already lie in any sufficiently later inaccessible rank. -/
theorem zhu_prefix_rank_bound
    (hw:M.IsOmega w)
    {n P V b u δ D:M.Domain}
    (stage:Fp_stage_d Z w η n P V b)
    (rank:V_d I δ D)(lim:M.IsLimitOrdinal δ)
    (uδ:M.mem u δ)(ou:M.IsOrdinal u)(wu:M.mem w u)
    (nw:M.mem n w)
    (cut:∀i κ,M.mem i n→Rd_entry_d i κ η→M.mem κ u):
    M.mem P D:=by
  have ud:=ZF.v_ordinal_mem_l I Z rank uδ
  have wd:=v_transitive_l I rank u ud w wu
  obtain ⟨S,sd,Scover⟩:=v_relation_cover_l I rank lim ud
  obtain ⟨Y,yd,wY,sY⟩:=v_joint_bound_l I rank wd sd
  apply v_relations_mem_l I rank lim yd
  intro p pp r rp
  have f: Fp_at_d I w η n p:=(stage.stage.conditions p).mp pp
  obtain ⟨i,s,rs⟩:=f.function.1 r rp
  have is:Rd_entry_d i s p:=⟨r,rs,rp⟩
  have iN: M.mem i n:=(f.domain i).mpr ⟨s,is⟩
  have iw: M.mem i w:=(hw.isOrdinal (ZF.modelsKP Z)).transitive n nw i iN
  obtain ⟨κ,m,ik,mw,sf⟩:=f.coordinates i s is
  have kU:=cut i κ iN ik
  have ss:M.mem s S:=Scover s (fun p pp=>by
    obtain ⟨a,am,d,dk,pair⟩:=(fn0_of_function_l (ZF.modelsKP Z) sf).1 p pp
    have aw: M.mem a w:=(hw.isOrdinal (ZF.modelsKP Z)).transitive m mw a am
    exact ⟨a,ou.transitive w wu a aw,d,ou.transitive κ kU d dk,pair⟩)
  exact ⟨i,wY i iw,s,sY s ss,rs⟩

#print axioms zhu_captured_product
#print axioms zhu_prefix_rank_bound
end UltimateL.RouteCol
