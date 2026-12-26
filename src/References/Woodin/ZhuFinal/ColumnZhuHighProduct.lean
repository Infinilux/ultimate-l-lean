import ColumnZhuCommonHGeneric
import ColumnZhuHighRankCapture

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3400000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_rank_fp_product
    {D : M.Domain} (tr : M.TransitiveSet D)
    (hn : Nonempty {x // M.mem x D}) (NZ : (rt_model_l D hn).Models ZF)
    {w η P R : M.Domain} (wv : M.mem w D) (av : M.mem η D)
    (pv : M.mem P D) (rv : M.mem R D)
    (prod : Fp_product_d Z w η P R) :
    Fp_product_d NZ ⟨w,wv⟩ ⟨η,av⟩ ⟨P,pv⟩ ⟨R,rv⟩ := by
  let N := rt_model_l D hn
  let j : N.Domain→M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ eq=>Subtype.ext eq
  have jf : ∀ a z,M.mem z (j a)↔∃ b,N.mem b a∧j b=z :=
    fun a z=>⟨fun h=>⟨⟨z,tr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  refine ⟨?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨n,nw,pf⟩ := (prod.conditions p.val).mp hp
      let n0 : N.Domain := ⟨n,tr w wv n nw⟩
      exact ⟨n0,nw,(image_fp_at_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf).mpr pf⟩
    · rintro ⟨n,nw,pf⟩
      exact (prod.conditions p.val).mpr ⟨n.val,nw,(image_fp_at_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf).mp pf⟩
  · intro p q
    exact (ent p q ⟨R,rv⟩).trans ((prod.order p.val q.val).trans
      (and_congr Iff.rfl (and_congr Iff.rfl (image_fp_le_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf (p:=p) (q:=q)).symm)))

theorem zhu_rank_fp_stage
    {D : M.Domain} (tr : M.TransitiveSet D)
    (hn : Nonempty {x // M.mem x D}) (NZ : (rt_model_l D hn).Models ZF)
    {w η n C R b : M.Domain} (wv : M.mem w D) (av : M.mem η D) (nv : M.mem n D)
    (cv : M.mem C D) (rv : M.mem R D) (bv : M.mem b D)
    (stage : Fp_stage_d Z w η n C R b) :
    Fp_stage_d NZ ⟨w,wv⟩ ⟨η,av⟩ ⟨n,nv⟩ ⟨C,cv⟩ ⟨R,rv⟩ ⟨b,bv⟩ := by
  let N := rt_model_l D hn
  let j : N.Domain→M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ eq=>Subtype.ext eq
  have jf : ∀ a z,M.mem z (j a)↔∃ b,N.mem b a∧j b=z :=
    fun a z=>⟨fun h=>⟨⟨z,tr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  refine ⟨⟨?_,?_⟩,?_,stage.member,?_⟩
  · intro p
    exact (stage.stage.conditions p.val).trans (image_fp_at_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf
      (ω:=⟨w,wv⟩) (A:=⟨η,av⟩) (n:=⟨n,nv⟩) (p:=p)).symm
  · intro p q
    exact (ent p q ⟨R,rv⟩).trans ((stage.stage.order p.val q.val).trans
      (and_congr Iff.rfl (and_congr Iff.rfl (image_fp_le_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf (p:=p) (q:=q)).symm)))
  · intro p pr
    obtain ⟨x,y,pp⟩ := stage.relation p.val pr
    obtain ⟨x0,y0,h,_,_⟩ := image_kpair_pull_l (ZF.modelsKP NZ) Z.1 j ji jf pp
    exact ⟨x0,y0,h⟩
  · intro p pp
    exact (ent p ⟨b,bv⟩ ⟨R,rv⟩).mpr (stage.top p.val pp)

/-- Full original product in the same genuine old high ZFC rank;
all parameters and its actual formula are transported by F0. -/
theorem zhu_high_fp_product
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R P0 R0 L L0 : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (fn : M.IsSetFunctionFromTo I η w L)
    (prod : Fp_product_d Z w η P R) :
    ∃ av0 : M.mem η0 high.old,∃ pv0 : M.mem P0 high.old,∃ rv0 : M.mem R0 high.old,∃ lv0 : M.mem L0 high.old,
      (let N := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
       let NZ := ZFC.models_zf_l high.oldZF
       N.IsOmega ⟨w,high.oldw⟩ ∧
       N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP NZ)) ⟨η0,av0⟩ ⟨w,high.oldw⟩ ⟨L0,lv0⟩∧
       Fp_product_d NZ ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨P0,pv0⟩ ⟨R0,rv0⟩) := by
  let hn : Nonempty {x // M.mem x D} := ⟨⟨w,ZF.v_ordinal_mem_l I Z rank above⟩⟩
  let O := rt_model_l D hn
  let OZ := ZFC.models_zf_l (zhu_inaccessible_rt_native CM hw above reg strong rank hn)
  let N := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
  let NZ := ZFC.models_zf_l high.oldZF
  have wD := ZF.v_ordinal_mem_l I Z rank above
  obtain ⟨w',_,we⟩ := S.F0iso.function.2.1 w S.omegaIn
  have eqw := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    (fun _ h=>h) ((S.F0read w w').mp we).2
  subst w'
  have av0 := (S.F0iso.member η D η0 high.old ae high.oldEdge).mp av
  have pv0 := (S.F0iso.member P D P0 high.old pe high.oldEdge).mp pv
  have rv0 := (S.F0iso.member R D R0 high.old re high.oldEdge).mp rv
  have lv0 := (S.F0iso.member L D L0 high.old le high.oldEdge).mp lv
  let ρ : Env O 4 := ⟨fun i=>[⟨w,wD⟩,⟨η,av⟩,⟨P,pv⟩,⟨R,rv⟩].get i,fun _=>⟨w,wD⟩⟩
  let τ : Env N 4 := ⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨P0,pv0⟩,⟨R0,rv0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let φ := fp_product_m (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have tr := (zhu_actual_ground_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso (v_transitive_l I rank) high.oldEdge hn ⟨⟨w,high.oldw⟩⟩
    φ (by decide) ρ τ (Fin.cases we (Fin.cases ae (Fin.cases pe (Fin.cases re (fun i=>Fin.elim0 i)))))).2
  have prod0 := (fp_product_sat_l NZ τ ..).mp (tr.mp ((fp_product_sat_l OZ ρ ..).mpr
    (zhu_rank_fp_product CM (v_transitive_l I rank) hn OZ wD av pv rv prod)))
  let j : N.Domain→M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ eq=>Subtype.ext eq
  have jf : ∀ a z,M.mem z (j a)↔∃ b,N.mem b a∧j b=z :=
    fun a z=>⟨fun h=>⟨⟨z,high.oldtr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have ow := (Subtype.ext ((image_omega_kp_l j ji jf NZ (ZF.modelsKP Z) ho).eq_l Z.1 hw) : o=(⟨w,high.oldw⟩ : N.Domain)) ▸ ho
  let ξ : Env M 3 := ⟨fun i=>[w,L,η].get i,fun _=>w⟩
  let ζ : Env M 3 := ⟨fun i=>[w,L0,η0].get i,fun _=>w⟩
  have ftr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2))
    (by decide) (fn0_delta_l ..) ξ ζ (Fin.cases we (Fin.cases le (Fin.cases ae (fun i=>Fin.elim0 i)))) ⟨⟨w,S.omegaIn⟩⟩
  let ζ0 : Env N 3 := ⟨fun i=>[⟨w,high.oldw⟩,⟨L0,lv0⟩,⟨η0,av0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  have eqenv : ζ.bound=(image_env_l j ζ0).bound := by
    funext i
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun t=>Fin.cases ?_ (fun z=>Fin.elim0 z) t) k) i <;> rfl
  have fin := (Formula.closed_env_l (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) (by decide) eqenv).mp
    (ftr.mp ((fn0_sat_l Z.1 ξ ..).mpr (fn0_of_function_l (ZF.modelsKP Z) fn)))
  have fn0 := fn0_function_l (ZF.modelsKP NZ) ((fn0_sat_l NZ.1 ζ0 ..).mp
    ((delta0_image_l j ji jf (fn0_delta_l ..) ζ0).mpr fin))
  exact ⟨av0,pv0,rv0,lv0,ow,fn0,prod0⟩

#print axioms zhu_rank_fp_product
#print axioms zhu_rank_fp_stage
#print axioms zhu_high_fp_product
end UltimateL.RouteCol
