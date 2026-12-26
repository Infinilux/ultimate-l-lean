import ColumnZhuPrefixNativeAbsorb

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5800000

section
variable {D Q R K : M.Domain} (B : ZhuBGValues CM D Q R K)
local_alias "B0" => B.base
local_alias "N" => smdl_structure_l I (R:=B0.T) B0.source.1.2.1
local_alias "NZ" => ZFC.models_zf_l B0.native
local_alias "J" => kp_pair_l (ZF.modelsKP NZ)
local_alias "G" => fun p : N.Domain=>M.mem p.val K
local_alias "F" => extension_l N NZ ⟨Q,B0.qD⟩ ⟨R,B0.rD⟩ ⟨Q,B0.qD⟩ G

/-- Actual bounded absorption, in a later genuine background which
contains and counts the earlier actual Y. The long prefix is a literal
set of that later background. Every earlier literal subset of old D
(e.g. a real) belongs to its actual long-prefix extension. -/
theorem zhu_prefix_actual_absorb
    {U w0 Hprev : M.Domain} (ut : M.TransitiveSet U)
    (un : Nonempty {x // M.mem x U}) (CU : (rt_model_l U un).Models ZFC)
    (yu : M.mem B0.Y U) (wu : M.mem w0 U) (hw0 : M.IsOmega w0)
    (count : (rt_model_l U un).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CU))) ⟨B0.Y,yu⟩ ⟨w0,wu⟩)
    {w κ a Coll T C S μ A W n k l P V c : N.Domain}
    (hw : N.IsOmega w) (card : N.IsUncountableCardinal J w κ)
    (OB : Cond_order_d N Coll T Coll)
    (top : ∀ q,N.mem q ⟨Q,B0.qD⟩→Entry_d N q a ⟨R,B0.rD⟩)
    (ha : M.mem a.val K)
    (size : N.CardinalLessOrEqual J ⟨Q,B0.qD⟩ κ) (hm : N.mem μ κ) (cs : N.CardinalLessOrEqual J C μ)
    (space : Fseq_space_d J w κ Coll)
    (ord : ∀ p q,Entry_d N p q T↔N.mem p Coll∧N.mem q Coll∧N.MemberSubset q p)
    (hk : N.mem k w) (hl : N.mem l w) (succ : N.SuccessorOf l k)
    (row : Entry_d N k κ A) (inh : ∃ x,N.mem x κ)
    (heights : N.IsSetFunctionFromTo J A w W)
    (nl : N.MemberSubset n l) (kn : ¬N.mem k n)
    (short : Fp_prefix_d NZ w A n C S) (long : Fp_prefix_d NZ w A l P V)
    (ps : N.CardinalLessOrEqual J P κ) (cc : N.mem c Coll)
    (prevY : M.mem Hprev B0.Y)
    (prev : Gset_d C.val S.val C.val D Hprev) :
    ∃ Hlong,M.mem Hlong U∧Gset_d P.val V.val P.val D Hlong∧
      (∀ q : N.Domain,N.mem q C→(M.mem q.val Hprev↔∃ p : N.Domain,M.mem p.val Hlong∧Fp_le_d J p q))∧
      ∃ L : ZhuBGValues CM D P.val V.val Hlong,
      M.MemberSubset L.base.Y U∧
      ∀ y,M.mem y B0.Y→M.MemberSubset y D→M.mem y L.base.Y := by
  let E := rt_model_l U un
  let EZ := ZFC.models_zf_l CU
  have gen := ((Smem_d.generic_code_l I Z.1 B0.source B0.transitive (ZF.modelsKP NZ)
    ⟨Q,B0.qD⟩ ⟨R,B0.rD⟩ ⟨Q,B0.qD⟩ K).mp B0.gset).2
  have gv := ZhuLowBackground.ground_filter CM B0
  let e : N.Domain→E.Domain := fun p=>⟨p.val,ut B0.Y yu p.val (gv.1 p.val p.property)⟩
  have ei : Function.Injective e := fun p q eq=>Subtype.ext (congrArg (fun x : E.Domain=>x.val) eq)
  have ef : ∀ b x,E.mem x (e b)↔∃ a,N.mem a b∧e a=x := by
    intro b x
    constructor
    · intro h
      let z : N.Domain := ⟨x.val,B0.transitive b.val b.property x.val h⟩
      -- membership of the native smdl source is its literal member view
      exact ⟨z,((B0.source.2 x.val b.val).mpr ⟨z.property,b.property,h⟩),Subtype.ext rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ((B0.source.2 a.val b.val).mp h).2.2
  have ni : Function.Injective (Subtype.val : N.Domain→M.Domain) := fun _ _ eq=>Subtype.ext eq
  have nf := smem_full_l I B0.source B0.transitive
  have em {x y : N.Domain} : M.mem x.val y.val↔N.mem x y := @image_member_l N M Subtype.val ni nf x y
  have Ocoll : Cond_order_d M Coll.val T.val Coll.val := image_cond_order_l (ZF.modelsKP NZ) Z.1 Subtype.val ni nf OB
  obtain ⟨yn,CY⟩ := ZhuLowBackground.target_native CM B0
  obtain ⟨Kfresh,kU,kc,kgen⟩ := zhu_actual_fresh_generic CM B0.Ytr yn (ZFC.models_zf_l CY) ut un CU yu wu hw0
    (gv.1 Coll.val Coll.property) (gv.1 T.val T.property) Ocoll (em.mpr cc) count
  obtain ⟨j,jc,jf,ji⟩ := check_map_l B0.order NZ gen ha
  have ground a : Gval_d N ⟨Q,B0.qD⟩ ⟨R,B0.rD⟩ ⟨Q,B0.qD⟩ G a (j a) :=
    (gval_check_map_l B0.order NZ gen ha j jc a (j a)).mpr rfl
  have pins a := B0.checks a (j a) (ground a)
  have qg := zhu_bg_native_generic CM B0 (pins Coll) (pins T) Ocoll kgen
  let Kf : E.Domain := ⟨Kfresh,kU⟩
  have gsame p : Em_generic_d j (fun p=>E.mem (e p) Kf) p↔M.mem (B0.e p) Kfresh := by
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (pins u).symm ▸ hu
    · intro hp
      have pq := (kgen.proper _ hp).1
      let u : N.Domain := ⟨B0.e p,B0.transitive Coll.val Coll.property (B0.e p) pq⟩
      exact ⟨u,hp,B0.inj (pins u)⟩
  have gK : Generic_d F (j Coll) (j T) (j Coll) (Em_generic_d j (fun p=>E.mem (e p) Kf)) :=
    (funext fun p=>propext (gsame p)).symm ▸ qg
  have subK : E.MemberSubset Kf (e Coll) := fun p hp=>(kgen.proper p.val hp).1
  let H : E.Domain := ⟨K,ut B0.Y yu K gv.2⟩
  have hit x : E.mem x H↔∃ p,G p∧e p=x := by
    constructor
    · intro hx
      let p : N.Domain := ⟨x.val,B0.transitive Q B0.qD x.val (B0.gset.proper x.val hx).1⟩
      exact ⟨p,hx,Subtype.ext rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain ⟨Y,Yeq⟩ := B0.onto Hprev prevY
  have gY0 := ((Smem_d.generic_code_l I Z.1 B0.source B0.transitive (ZF.modelsKP NZ) C S C Hprev).mp prev).2
  have readY q : F.mem (j q) Y↔M.mem q.val Hprev := by
    have h := image_member_l B0.e B0.inj B0.full (a:=j q) (b:=Y)
    rw [pins q,Yeq] at h
    exact h.symm
  have gY : Generic_d N C S C (fun q=>F.mem (j q) Y) := (funext fun q=>propext (readY q)).symm ▸ gY0
  have subY : F.MemberSubset Y (j C) := by
    intro p hp
    have ph := (image_member_l B0.e B0.inj B0.full).mpr hp
    have h := (prev.proper (B0.e p) (Yeq ▸ ph)).1
    exact (image_member_l B0.e B0.inj B0.full).mp ((pins C).symm ▸ h)
  let H0 : E.Domain := ⟨Hprev,ut B0.Y yu Hprev prevY⟩
  have hprev x : E.mem x H0↔∃ p,F.mem (j p) Y∧e p=x := by
    constructor
    · intro hx
      let p : N.Domain := ⟨x.val,B0.transitive C.val C.property x.val (prev.proper x.val hx).1⟩
      exact ⟨p,(readY p).mpr hx,Subtype.ext rfl⟩
    · rintro ⟨p,h,rfl⟩
      exact (readY p).mp h
  obtain ⟨Hlong,hsub,hproj,hgen,f,fi,ff,fcheck⟩ :=
    zhu_prefix_native_absorb B0.native EZ hw card B0.order OB top size hm cs space ord
      hk hl succ row inh heights nl kn short long ps gen ha j ji jf jc e ei ef hit subK gK subY gY hprev
  have actualSub : M.MemberSubset Hlong.val P.val := fun p hp=>hsub ⟨p,ut Hlong.val Hlong.property p hp⟩ hp
  have actualG : Gset_d P.val V.val P.val D Hlong.val :=
    (Smem_d.generic_code_l I Z.1 B0.source B0.transitive (ZF.modelsKP NZ) P V P Hlong.val).mpr ⟨actualSub,hgen⟩
  obtain ⟨A0,P0,Y0,F0,inside,names,ed,ev,e0,e0i,range,onto,full,values⟩ :=
    zhu_background_value_table CM B0.source B0.transitive NZ (long.order_l NZ) actualG
  have checks := zhu_background_ground_fixed CM B0.source B0.transitive B0.native (long.order_l NZ)
    actualG names ed ev e0 values
  let L0 : ZhuLowBackground CM D P.val V.val Hlong.val := {
    c:=B0.c,T:=B0.T,source:=B0.source,transitive:=B0.transitive,native:=B0.native,
    qD:=P.property,rD:=V.property,order:=long.order_l NZ,gset:=actualG,Y:=Y0,Ytr:=ev.transitive,
    e:=e0,range:=range,inj:=e0i,full:=full,checks:=checks,onto:=onto }
  let Ldata : ZhuBGValues CM D P.val V.val Hlong.val :=
    {base:=L0,A:=A0,P:=P0,F:=F0,inside:=inside,names:=names,edges:=ed,valuation:=ev,values:=values}
  refine ⟨Hlong.val,Hlong.property,actualG,fun q hq=>(readY q).symm.trans (hproj q hq),Ldata,?_,?_⟩
  · intro y hy
    obtain ⟨S0,τ,sd,ts,supp,val⟩ := Ldata.mem_value CM hy
    exact zhu_value_in_transitive CM ut un EZ Hlong.property (ut B0.Y yu S0 (gv.1 S0 sd)) ts val
  · intro y hy yD
    obtain ⟨x,xy⟩ := B0.onto y hy
    have eq : e0 (f x)=y := by
      apply Z.1.eq_of_same_members
      intro z
      constructor
      · intro hz
        obtain ⟨v,vf,rfl⟩ := (full (f x) z).mp hz
        obtain ⟨r,rx,rv⟩ := (ff x v).mp vf
        have zy := xy ▸ (B0.full x (B0.e r)).mpr ⟨r,rx,rfl⟩
        let a : N.Domain := ⟨B0.e r,yD _ zy⟩
        have rj : j a=r := B0.inj (pins a)
        have pin := checks a (f (j a)) (fcheck a)
        have eqz : e0 v=B0.e r := (congrArg e0 (rv.symm.trans (congrArg f rj.symm))).trans pin
        exact eqz.symm ▸ zy
      · intro zy
        let a : N.Domain := ⟨z,yD z zy⟩
        have rx : F.mem (j a) x := by
          obtain ⟨r,rx,rz⟩ := (B0.full x z).mp (xy.symm ▸ zy)
          have eqr := B0.inj ((pins a).trans rz.symm)
          exact eqr.symm ▸ rx
        exact (full (f x) z).mpr ⟨f (j a),(ff x _).mpr ⟨j a,rx,rfl⟩,checks a _ (fcheck a)⟩
    exact eq ▸ range (f x)

#print axioms zhu_prefix_actual_absorb
end
end UltimateL.RouteCol
