import UltimateL_WoodinGHSteelTailNames
import UltimateL_WoodinGHSteelDenseQueryTransport
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! Drop an actual initial block from the cofinal symmetric
product. The retained joint first-block absorption theorem and the
literal name compatibility at all prefixes imply exact equality of
the two canonical symmetric real sets in matching full extensions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

private theorem gh_steel_promote_prefix_real
    {w η P U W n m A S a B T b : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w)
    (fa : M.IsSetFunctionFromTo I η w W) (prod : Fp_product_d Z w η P U)
    (old : Fp_stage_d Z w η n A S a) (late : Fp_stage_d Z w η m B T b)
    (sub : M.MemberSubset n m) {G} (gen : Generic_d M P U P G)
    {y : (ext M Z P U P G).Domain}
    (hy : GhPrefixReal (w:=w) (A:=A) (S:=S) Z y) :
    GhPrefixReal (w:=w) (A:=B) (S:=T) Z y := by
  obtain ⟨k,kg,τ,x,tx,ty,fn⟩ := hy
  obtain ⟨σ,ns,sy⟩ := old.stage.name_extend_l Z hw nw mw fa prod late.stage sub gen (qval_name_l tx) ty
  obtain_dep ⟨small,e,ei,ef,keep,base⟩ := late.stage.extension_l Z prod hw mw fa gen
  let D := ext M Z B T B (fun p => M.mem p B ∧ G p)
  let E := ext M Z P U P G
  let OD := late.stage.order_l Z
  have ZD : D.Models ZF := preserves_zf_l OD Z small
  have ZE : E.Models ZF := preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨p,hp⟩ := small.inhabited
  obtain ⟨j,jc,_,_⟩ := check_map_l OD Z small hp
  have jg a := (gval_check_map_l OD Z small hp j jc a (j a)).mpr rfl
  obtain ⟨z,sz⟩ := name_value_l (R:=T) (z:=B) (U:=fun p => M.mem p B ∧ G p) ns
  have zy : e z = y := qval_unique_l (keep z σ sz) sy
  have fy : Fn0_d ((e ∘ j) w) ((e ∘ j) w) y :=
    Rp_value_d.function_l Z hw fa prod gen (e ∘ j) (fun a => base a (j a) (jg a))
      ⟨n,A,S,a,nw,old,k,kg,τ,x,tx,ty,fn⟩
  have reflect : Fn0_d (j w) (j w) z ↔ Fn0_d (e (j w)) (e (j w)) (e z) :=
    by transferₛ via e using [ZD.1]
  exact ⟨j,jg,σ,z,sz,sy,reflect.mpr (zy.symm ▸ fy)⟩

set_option maxHeartbeats 10500000 in
theorem gh_steel_collapse_tail_symmetric_reals
    {w o η η' κ κ' W W' P U D V r r' : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    (factorHeight : Cons_d I o κ η' η)
    (height : M.IsSetFunctionFromTo I η w W) (tailHeight : M.IsSetFunctionFromTo I η' w W')
    (newFirst : Entry_d M o κ' η') (card : M.IsUncountableCardinal I w κ')
    (less : M.mem κ κ')
    (old : Fp_product_d Z w η P U) (tail : Fp_product_d Z w η' D V)
    (oldName : Rp_name_d Z w η P r) (newName : Rp_name_d Z w η' D r')
    {G} (gen : Generic_d M P U P G) :
    ∃ H, Generic_d M D V D H ∧
      ∃ e : (ext M Z D V D H).Domain → (ext M Z P U P G).Domain,
      (∀ a b, (ext M Z D V D H).mem a b ↔ (ext M Z P U P G).mem (e a) (e b)) ∧
      Function.Injective e ∧ Function.Surjective e ∧
      (∀ a x, Gval_d M D V D H a x ↔ Gval_d M P U P G a (e x)) ∧
      ∃ X Y, Qval_d M D V D H r' X ∧ Qval_d M P U P G r Y ∧ e X = Y := by
  have ho := hw.empty_mem_l Z.1 empty
  obtain ⟨one,first,onew⟩ := hw.1.2 o ho
  obtain ⟨A,S,J,R,F,space,OA,ao,joint,OJ,DM,_,surj,compat⟩ :=
    gh_steel_collapse_drop_first Z hw ho empty factorHeight old tail
  have hC : M.mem o A := (space o).mpr ⟨o,ho,ds_empty_fun_l I empty⟩
  have aTop p (hp : M.mem p A) : Entry_d M p o S :=
    (ao p o).mpr ⟨hp,hC,fun a ha => (empty a ha).elim⟩
  have inf : M.IsInfiniteCardinal I w κ' :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive w card.2)⟩
  have size := ZF.fseq_bound_l I Z hw inf
    (ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset less)) space
  let K := Pull_generic_d M F G
  obtain ⟨p,hp⟩ := gen.inhabited
  let OP := old.order_l Z
  have dense t (h : Below_d M P U P t p) := DM.dense t h.1 h.2.1
  have jGen : Generic_d M J R J K := reg_generic_l OJ OP Z (DM.regular_l OP) gen
    ((DM.regular_l OP).dense_hit_l Z OP gen hp dense)
  obtain ⟨e,eVal,eMem,eInj,eOnto,eg⟩ := (DM.regular_l OP).dense_ground_values_l Z OJ OP
    DM.functional gen hp dense
  obtain ⟨H,h,f,fMem,fInj,fOnto,fg,X,xv,charts,xRead⟩ :=
    gh_joint_symmetric_reals C hw ho empty onew first tailHeight newFirst card size OA hC aTop tail newName
      joint OJ jGen
  obtain ⟨Y,yv,yRead⟩ := oldName.value_l Z hw height old gen
  let New := ext M Z D V D H
  let Old := ext M Z P U P G
  let Mid := ext M Z J R J K
  let q := e ∘ f
  have comp a b : New.mem a b ↔ Old.mem (q a) (q b) := (fMem a b).trans (eMem (f a) (f b))
  refine ⟨H,h,q,comp,eInj.comp fInj,eOnto.comp fOnto,fun a x => (fg a x).trans (eg a (f x)),X,Y,xv,yv,?_⟩
  refine (preserves_zf_l OP Z gen).1.eq_of_same_members _ _ (fun y => ?_)
  obtain ⟨z,rfl⟩ := eOnto y
  have rel n (hn : M.mem n w) (ne : n ≠ o) m A T b (hm : M.mem m w)
      (suc : M.SuccessorOf m n) (s : Fp_stage_d Z w η m A T b) :
      (charts n hn ne).Real Z z ↔ GhPrefixReal (w:=w) (A:=A) (S:=T) Z (e z) := by
    let ch := charts n hn ne
    change GhPrefixReal (w:=w) (A:=ch.D) (S:=ch.V) Z z ↔ _
    exact gh_steel_tail_prefix_names Z hw empty hn hm suc height tailHeight old tail OA OJ ch.order
      hC aTop joint ch.joint s ch.stage DM surj compat gen jGen e eVal eInj z
  change Old.mem (e z) (e (f X)) ↔ Old.mem (e z) Y
  refine (eMem z (f X)).symm.trans ((xRead z).trans (Iff.trans ?_ (yRead (e z)).symm))
  constructor
  · rintro ⟨n,hn,ne,hr⟩
    obtain ⟨m,sc,mw⟩ := hw.1.2 n hn
    obtain ⟨B,S,b,st⟩ := old.stage_l Z hw mw height
    exact ⟨m,B,S,b,mw,st,(rel n hn ne m B S b mw sc st).mp hr⟩
  · rintro ⟨m,B,S,b,mw,st,re⟩
    have choose : ∃ n D, M.mem n w ∧ n ≠ o ∧ M.mem D w ∧ M.SuccessorOf D n ∧ M.MemberSubset m D := by
      classical
      by_cases me : m = o
      · obtain ⟨v,sv,vw⟩ := hw.1.2 one onew
        exact ⟨one,v,onew,fun eq => empty o (eq ▸ first.predecessor_mem),vw,sv,
          fun x hx => (empty x (me ▸ hx)).elim⟩
      · obtain ⟨v,sv,vw⟩ := hw.1.2 m mw
        exact ⟨m,v,mw,me,vw,sv,fun a h => (sv a).mpr (.inl h)⟩
    obtain ⟨n,m',hn,ne,hm',suc,sub⟩ := choose
    obtain ⟨B',S',b',st'⟩ := old.stage_l Z hw hm' height
    have ready := gh_steel_promote_prefix_real C hw mw hm' height old st st' sub gen re
    exact ⟨n,hn,ne,(rel n hn ne m' B' S' b' hm' suc st').mpr ready⟩

set_option maxHeartbeats 9000000 in
theorem gh_steel_checked_top_drop_first
    {w o η η' κ κ' W W' P U D V r r' : M.Domain}
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    (factorHeight : Cons_d I o κ η' η)
    (height : M.IsSetFunctionFromTo I η w W) (tailHeight : M.IsSetFunctionFromTo I η' w W')
    (newFirst : Entry_d M o κ' η') (card : M.IsUncountableCardinal I w κ')
    (less : M.mem κ κ')
    (old : Fp_product_d Z w η P U) (tail : Fp_product_d Z w η' D V)
    (oldName : Rp_name_d Z w η P r) (newName : Rp_name_d Z w η' D r')
    {n : Nat} (χ : Formula 1 (n+11)) (cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain) :
    GhSteelCheckedTop χ P U o r params ↔ GhSteelCheckedTop χ D V o r' params := by
  obtain ⟨num,onto⟩ := count
  have ho := (old.empty_top_l Z hw empty).1
  let OP := old.order_l Z
  have ne : o ≠ P := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ ho)
  obtain ⟨G,gen,go⟩ := internal_generic_l OP num onto ho ne
  obtain ⟨H,h,e,em,ei,eo,eg,X,Y,xv,yv,xy⟩ := gh_steel_collapse_tail_symmetric_reals C hw empty
    factorHeight height tailHeight newFirst card less old tail oldName newName gen
  let ON := tail.order_l Z
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨k,kc,_,_⟩ := check_map_l ON Z h hp
  have kg a := (gval_check_map_l ON Z h hp k kc a (k a)).mpr rfl
  have ek a := (eg a (k a)).mp (kg a)
  have ZN := preserves_zf_l ON Z h
  have ZO := preserves_zf_l OP Z gen
  have ef a b : (ext M Z P U P G).mem b (e a) ↔ ∃ z, (ext M Z D V D H).mem z a ∧ e z = b := by
    constructor
    · intro hb
      obtain ⟨z,rfl⟩ := eo b
      exact ⟨z,(em z a).mpr hb,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact (em z a).mp hz
  have same := formula_image_l e eo em χ
    (ghSteelCase1CheckedEnv X k params)
  have eq : (ghSteelCase1CheckedEnv Y (e ∘ k) params).bound =
      (image_env_l e (ghSteelCase1CheckedEnv X k params)).bound := funext (Fin.cases xy.symm (fun i => rfl))
  have checkOld := gh_steel_checked_top_truth Z hw height old oldName empty χ cl params gen (e ∘ k) ek yv
  have checkNew := gh_steel_checked_top_truth Z hw tailHeight tail newName empty χ cl params h k kg xv
  exact checkOld.trans ((Formula.closed_env_l χ cl eq).trans (same.symm.trans checkNew.symm))

#print axioms gh_steel_collapse_tail_symmetric_reals
#print axioms gh_steel_checked_top_drop_first
end UltimateL.Intro.RankMarker
