import UltimateL_WoodinGHWoodinProductGlobal

/-! Each element of the actual transitive product admits a single
ambient ordinal label. The representative of the element need not
itself be OD. Internal choice of a relative-OD ordinal description in
each row, followed by the genuine native collapse, gives the label. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P w : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate OrdRow / ordRow_m (F f i k) in M using J :=
  ⟪∃ p a, rd_entry0_sat_l(i,p,F) ∧ rd_entry0_sat_l(i,a,f) ∧ Ob_eval_d(k,p,a)⟫

/-- Ordinals and the varying p_i are evaluated in M. In particular
there is no assumption that an inner HOD calculates its own OD codes
correctly. -/
theorem ordinal_descriptions (params : Fn0_d I P F) (s : Section I F) :
    ∃ k : Section I F, ∀ i : Index I, Ob_eval_d J (val k i) (param params i) (val s i) := by
  let ψ : BinarySchema 2 := ⟨closedₛ ordRow_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let η : Env M 2 := ⟨fun j => [F,s.graph].get j,fun _ => I⟩
  have law i k : ψ.denote η i k ↔ OrdRow Z F s.graph i k := by
    simp only [ψ,schema_eval,ordRow_sat_l Z Z.1]
    rfl
  obtain ⟨Y,g,fn,sel⟩ := varying_hod_schema Z params ψ η (fun i ii => by
    let j : Index I := ⟨i,ii⟩
    have od := oa_bracket_l.mp (ha_oa_l (atRow Z params j s).property)
    obtain ⟨k,desc⟩ := (ob_code_l J Z).mp od
    exact ⟨k,(law i k).mpr ⟨param params j,val s j,param_entry params j,val_entry s j,desc⟩⟩)
    (fun i _ p _ k hk => by
      obtain ⟨_,_,_,_,t,ev,_⟩ := (law i k).mp hk
      exact ha_ordinal_l Z false p (od_eval_ordinal_l J Z ev))
  let k : Section I F := ⟨Y,g,fn,fun i p a ip ia => (sel i a ia).2 p ip⟩
  refine ⟨k,fun i => ?_⟩
  obtain ⟨p,a,ip,ia,ok⟩ := (law i.val (val k i)).mp (sel _ _ (val_entry k i)).1
  have pe := (fn0_function_l K params).1.2 _ _ _ (param_entry params i) ip
  exact pe.symm ▸ (value_eq Z s ia).symm ▸ ok

set_predicate CodedNative / codedNative_m (I U F d x) in M using Z, Z.1, J :=
  ⟪∃ f g, NativeValue(I,U,F,f,x) ∧ NativeValue(I,U,F,g,d) ∧
    ∀ i ∈ I, ∀ k, rd_entry0_sat_l(i,k,g) → OrdRow(F,f,i,k)⟫

theorem coded_native_unique (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) {d x y : M.Domain}
    (h : CodedNative Z I U F d x) (q : CodedNative Z I U F d y) : x = y := by
  obtain ⟨f,k,fx,kd,read⟩ := h
  obtain ⟨g,l,gy,ld,read'⟩ := q
  obtain ⟨A,au,eq⟩ := (native_value_equal Z hw dc params u cc kd ld).mp rfl
  apply (native_value_equal Z hw dc params u cc fx gy).mpr
  refine ⟨A,au,fun i ia => ?_⟩
  have ii := u.1.1 A au i ia
  obtain ⟨d,ik,il⟩ := eq i ia
  obtain ⟨p,a,ip,fa,ea⟩ := read i ii d ik
  obtain ⟨p',b,ip',gb,eb⟩ := read' i ii d il
  obtain rfl := (fn0_function_l K params).1.2 i p p' ip ip'
  exact ⟨a,fa,(ob_eval_unique_l J Z ea eb).symm ▸ gb⟩

theorem coded_native_exists (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) (x : (model Z u.1 F).Domain) :
    ∃ d, M.IsOrdinal d ∧ CodedNative Z I U F d ((fullMap Z hw dc params u cc).map x) := by
  refine Quotient.inductionOn x (fun s => ?_)
  obtain ⟨k,desc⟩ := ordinal_descriptions Z params s
  let e := fullMap Z hw dc params u cc
  let W := ZFC.models_zf_l (model_zfc Z params u)
  have row (i : Index I) : (hb_model_l Z (param params i)).IsOrdinal (atRow Z params i k) := by
    let N := hb_model_l Z (param params i)
    let v : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
      fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
    obtain ⟨_,ev,_⟩ := desc i
    exact (KP.kp_ord_image_l (ZF.modelsKP (hb_model_zf_l Z (param params i))) K v.map v.inj v.full).mpr
      (od_eval_ordinal_l J Z ev)
  let a : Fin 1 → Section I F := fun _ => k
  have o : (model Z u.1 F).IsOrdinal (germ u.1 k) :=
    (Formula.satisfies_isOrdinal_iff (productEnv Z u.1 a k) (.bound 0)).mp
      ((los Z params u (Formula.isOrdinal (.bound 0)) (Formula.isOrdinal_freeClosed _ rfl) a k).mpr
        ⟨I,u.1.2.1,fun i _ => (Formula.satisfies_isOrdinal_iff (localEnv Z params i a k) (.bound 0)).mpr (row i)⟩)
  refine ⟨e.map (germ u.1 k),(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp o,
    s.graph,k.graph,collapse_spec Z hw dc params u cc s,collapse_spec Z hw dc params u cc k,?_⟩
  intro i ii d ik
  let j : Index I := ⟨i,ii⟩
  exact ⟨param params j,val s j,param_entry params j,val_entry s j,(value_eq Z k (i:=j) ik) ▸ desc j⟩

#print axioms ordinal_descriptions
#print axioms coded_native_unique
#print axioms coded_native_exists
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
