import ColumnZhuHighProduct

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3800000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- All actual captured old prefix carriers of a full product inside
the high rank have their literal native stage specifications. -/
theorem zhu_high_fp_prefix
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R n Cn Rn b C0 R0 : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (av : M.mem η D) (av0 : M.mem η0 high.old) (ae : Rd_entry_d η η0 S.F0)
    (pv : M.mem P D) (prod : Fp_product_d Z w η P R)
    (nw : M.mem n w) (old : Fp_stage_d Z w η n Cn Rn b)
    (ce : Rd_entry_d Cn C0 S.F0) (re : Rd_entry_d Rn R0 S.F0) :
    ∃ nv0 : M.mem n high.old,∃ cv0 : M.mem C0 high.old,∃ rv0 : M.mem R0 high.old,
      Fp_prefix_d (ZFC.models_zf_l high.oldZF) ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨n,nv0⟩ ⟨C0,cv0⟩ ⟨R0,rv0⟩ := by
  have wD := ZF.v_ordinal_mem_l I Z rank above
  have nD := v_transitive_l I rank w wD n nw
  have cD := v_subset_mem_l I rank pv (fun p hp=>(prod.conditions p).mpr ⟨n,nw,(old.stage.conditions p).mp hp⟩)
  have rD := v_relation_mem_l I rank reg.isLimitOrdinal cD (fun p hp=>by
    obtain ⟨a,b,pp⟩ := old.relation p hp
    have h := (old.stage.order a b).mp ⟨p,pp,hp⟩
    exact ⟨a,h.1,b,h.2.1,pp⟩)
  have bD := v_transitive_l I rank Cn cD b old.member
  obtain ⟨w',_,we⟩ := S.F0iso.function.2.1 w S.omegaIn
  have eqw := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    (fun _ h=>h) ((S.F0read w w').mp we).2
  subst w'
  obtain ⟨n',_,ne⟩ := S.F0iso.function.2.1 n (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw)
  have neq := zhu_ground_natural_fixed CM hw (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    S.F0read nw ne
  subst n'
  have nv0 := (S.F0iso.member n D n high.old ne high.oldEdge).mp nD
  have cv0 := (S.F0iso.member Cn D C0 high.old ce high.oldEdge).mp cD
  have rv0 := (S.F0iso.member Rn D R0 high.old re high.oldEdge).mp rD
  let hn : Nonempty {x // M.mem x D} := ⟨⟨w,wD⟩⟩
  let O := rt_model_l D hn
  let OZ := ZFC.models_zf_l (zhu_inaccessible_rt_native CM hw above reg strong rank hn)
  let N := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
  let NZ := ZFC.models_zf_l high.oldZF
  let ρ : Env O 5 := ⟨fun i=>[⟨w,wD⟩,⟨η,av⟩,⟨n,nD⟩,⟨Cn,cD⟩,⟨Rn,rD⟩].get i,fun _=>⟨w,wD⟩⟩
  let τ : Env N 5 := ⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨n,nv0⟩,⟨C0,cv0⟩,⟨R0,rv0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let φ := fp_prefix_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr := (zhu_actual_ground_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso (v_transitive_l I rank) high.oldEdge hn ⟨⟨w,high.oldw⟩⟩
    φ (by decide) ρ τ (Fin.cases we (Fin.cases ae (Fin.cases ne (Fin.cases ce (Fin.cases re (fun i=>Fin.elim0 i))))))).2
  exact ⟨nv0,cv0,rv0,(fp_prefix_sat_l NZ τ ..).mp (tr.mp ((fp_prefix_sat_l OZ ρ ..).mpr
    (zhu_rank_fp_stage CM (v_transitive_l I rank) hn OZ wD av nD cD rD bD old).stage))⟩

include CM in
/-- A true ambient literal generic over a larger domain restricts to
the actual transitive high ground. -/
theorem zhu_rt_generic_of_gset
    {D W P R H : M.Domain} (tr : M.TransitiveSet D)
    (hn : Nonempty {x // M.mem x D})
    (NZ : (rt_model_l D hn).Models ZF) (sub : M.MemberSubset D W)
    (pv : M.mem P D) (rv : M.mem R D) (gen : Gset_d P R P W H) :
    Generic_d (rt_model_l D hn) ⟨P,pv⟩ ⟨R,rv⟩ ⟨P,pv⟩ (fun p=>M.mem p.val H) := by
  let N := rt_model_l D hn
  let j : N.Domain→M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ eq=>Subtype.ext eq
  have jf : ∀ a z,M.mem z (j a)↔∃ b,N.mem b a∧j b=z :=
    fun a z=>⟨fun h=>⟨⟨z,tr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let Pn : N.Domain := ⟨P,pv⟩
  let Rn : N.Domain := ⟨R,rv⟩
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p pH
    exact ⟨(gen.proper p.val pH).1,fun h=>(gen.proper p.val pH).2 (congrArg (fun (z:N.Domain)=>z.val) h)⟩
  · obtain ⟨p,pH⟩ := gen.inhabited
    exact ⟨⟨p,tr P pv p (gen.proper p pH).1⟩,pH⟩
  · intro p q pH qP pq
    exact gen.upward p.val q.val pH qP ((ent p q Rn).mp pq)
  · intro p q pH qH
    obtain ⟨r,rH,rp,rq⟩ := gen.directed p.val q.val pH qH
    let r0 : N.Domain := ⟨r,tr P pv r (gen.proper r rH).1⟩
    exact ⟨r0,rH,(ent r0 p Rn).mpr rp,(ent r0 q Rn).mpr rq⟩
  · intro p pH A dense
    have hd := (image_dense_set_kp_l Z.1 j ji jf (ZF.modelsKP NZ) (B:=Pn) (R:=Rn) (z:=Pn) (D:=A) (p:=p)).mpr dense
    obtain ⟨q,qH,qa⟩ := gen.meets p.val pH A.val (sub A.val A.property) hd
    exact ⟨⟨q,tr P pv q (gen.proper q qH).1⟩,qH,qa⟩

#print axioms zhu_high_fp_prefix
#print axioms zhu_rt_generic_of_gset
end UltimateL.RouteCol
