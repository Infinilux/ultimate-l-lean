import UltimateL_WoodinBoundedNativeTail
import UltimateL_WoodinNativeRaisedSquare
import UltimateL_WoodinWilsonRealizedProbe
import UltimateL_BoundedLevyRows
import YesMetaZFC.Model.Forcing.Boolean.QuotientProjection
import YesMetaZFC.SetTheory.CumulativeClosure
import UltimateL_WoodinRaisedRank
import UltimateL_WoodinWilsonOldSection

/-! # The two old signs on every actual raised-stage real

Both comparisons live in the original raised quotient, not in a
hypothesized common full ordinary extension. The old sign is read in the
source inaccessible-rank quotient, the lifted sign in the native target
quotient. The clipped chart itself is interpreted in the larger native
rank. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel
universe u v a b d

section NativeRegularity
variable {A : Structure.{u}} {M : Structure.{v}}
private theorem reg_embed_pull_full (ZA : A.Models ZF) (ZM : M.Models ZF) (e : FullMap A M)
    {P R z Q S w F : A.Domain}
    (reg : Reg_embed_d M (e.map P) (e.map R) (e.map z) (e.map Q) (e.map S) (e.map w) (e.map F)) :
    Reg_embed_d A P R z Q S w F := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZA)) ZM.1
  have em {x y} : M.mem (e.map x) (e.map y) ↔ A.mem x y := e.mem
  have cmp {B T v x y} : Cmp_d M (e.map B) (e.map T) (e.map v) (e.map x) (e.map y) ↔
      Cmp_d A B T v x y := image_cmp_l ZA ZM.1 e.map e.inj e.full
  have nz {x y} (h : x ≠ y) : e.map x ≠ e.map y := fun eq => h (e.inj eq)
  have reflNz {x y} (h : e.map x ≠ e.map y) : x ≠ y := fun eq => h (congrArg e.map eq)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,xy⟩ := reg.graph (e.map p) (em.mpr hp)
    obtain ⟨r,s,rs,_,_⟩ := image_kpair_pull_l (ZF.modelsKP ZA) ZM.1 e.map e.inj e.full xy
    exact ⟨r,s,rs⟩
  · intro p hp pn
    obtain ⟨x,px⟩ := reg.total (e.map p) (em.mpr hp) (nz pn)
    obtain ⟨q,_,rfl⟩ := (e.full Q x).mp ((reg.domain _ _ px).2.2.1)
    exact ⟨q,(ent p q F).mpr px⟩
  · intro p x px
    obtain ⟨hp,pn,hx,xn⟩ := reg.domain _ _ ((ent p x F).mp px)
    exact ⟨em.mp hp,reflNz pn,em.mp hx,reflNz xn⟩
  · intro p x y px py
    exact e.inj (reg.functional _ _ _ ((ent p x F).mp px) ((ent p y F).mp py))
  · intro p q x px qx
    exact e.inj (reg.injective _ _ _ ((ent p x F).mp px) ((ent q x F).mp qx))
  · intro p q x y px qy
    exact (ent x y S).trans ((reg.order _ _ _ _ ((ent p x F).mp px) ((ent q y F).mp qy)).trans (ent p q R).symm)
  · intro p q x y px qy
    exact cmp.symm.trans ((reg.compat _ _ _ _ ((ent p x F).mp px) ((ent q y F).mp qy)).trans cmp)
  · intro x hx xn
    obtain ⟨p,hp,pn,red⟩ := reg.reduction (e.map x) (em.mpr hx) (nz xn)
    obtain ⟨q,hq,rfl⟩ := (e.full P p).mp hp
    exact ⟨q,hq,reflNz pn,fun r y ry rq => cmp.mp (red _ _ ((ent r y F).mp ry) ((ent r q R).mp rq))⟩


variable {M : Structure.{u}}
private theorem literal_regular_inside_rank (Z : M.Models ZF) {θ T : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ T) (lim : M.IsLimitOrdinal θ)
    (nt : Nonempty {x // M.mem x T}) (ZT : (rt_model_l T nt).Models ZF)
    {P₀ R₀ P R : (rt_model_l T nt).Domain} {F : M.Domain}
    (reg : Reg_embed_d M P₀.val R₀.val P₀.val P.val R.val P.val F)
    (edge : ∀ p q, Entry_d M p q F ↔ M.mem p P₀.val ∧ p = q) :
    let D := rt_model_l T nt
    ∃ f : D.Domain, f.val = F ∧ Reg_embed_d D P₀ R₀ P₀ P R P f ∧
      ∀ p q, Entry_d D p q f ↔ D.mem p P₀ ∧ p = q := by
  intro D
  let I := kp_pair_l (ZF.modelsKP Z)
  let e : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y => by
    change M.mem y a.val ↔ ∃ b : D.Domain, M.mem b.val a.val ∧ b.val = y
    exact ⟨fun h => ⟨⟨y,v_transitive_l I rank _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I P₀.val P.val
  have BT := ZF.v_product_mem_l I Z rank lim P₀.property P.property prod
  have fixed : M.mem F T := v_subset_mem_l I rank BT (fun a ha => by
    obtain ⟨p,q,pair⟩ := reg.graph a ha
    have pp := reg.domain p q ⟨a,pair,ha⟩
    exact (prod a).mpr ⟨p,pp.1,q,pp.2.2.1,pair⟩)
  let f : D.Domain := ⟨F,fixed⟩
  have en := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZT)) Z.1
  refine ⟨f,rfl,reg_embed_pull_full ZT Z e reg,fun p q => (en p q f).trans ?_⟩
  exact (edge p.val q.val).trans (and_congr_right fun _ => ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)



end NativeRegularity

section NativeChart
variable {M : Structure.{u}} {N : Structure.{v}} {A : Structure.{a}} {B : Structure.{b}} {E : Structure.{d}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)

/-- The realized seed chart in the common ambient requires only the ground
rank containing its own graph, the old arguments and its values. -/
private theorem realized_seed_branch_chart_from_native_rank
    (ZE : E.Models ZF)
    (a : FullMap A E) (k : FullMap B E)
    {θ U δ T₀ X₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed CM CN δ T₀ j s) (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T₀)
    (rankU : V_d I θ U) (tU : M.mem T₀ U)
    (inside : M.MemberSubset T₀ X₀)
    (tr : N.TransitiveSet (j X₀)) (wX : N.mem W (j X₀))
    (nt : Nonempty {x // M.mem x T₀}) (nx : Nonempty {y // N.mem y (j X₀)})
    (nU : Nonempty {x // M.mem x U}) (ZU : (rt_model_l U nU).Models ZF)
    (ground : FullMap (rt_model_l U nU) E)
    (real : FullMap (rt_model_l (j X₀) nx) M)
    (fixedGround : ∀ x (xt : M.mem x T₀), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (chartU : M.mem chart U) (bU : M.mem B₀ U)
    (chartFn : M.IsSetFunctionFromTo I chart X₀ B₀)
    (chartRows : ∀ x (hx : M.mem x X₀),
      Rd_entry_d x (real.map ⟨j x,(Elementary.mem h.el x X₀).mpr hx⟩) chart)
    (p : FullMap (rt_model_l T₀ nt) A) (J : A.Domain → B.Domain)
    (left : ∀ x, a.map (p.map x) = ground.map ⟨x.val,v_transitive_l I rankU _ tU _ x.property⟩)
    (right : ∀ x (y : (rt_model_l U nU).Domain),
      y.val = real.map ⟨j x.val,(Elementary.mem h.el x.val X₀).mpr (inside x.val x.property)⟩ →
        k.map (J (p.map x)) = ground.map y)
    {Y ω : (rt_model_l T₀ nt).Domain} (omegaBelow : M.mem ω.val δ) :
    a.map (p.map ω) = k.map (J (p.map ω)) ∧
      (∀ n, A.mem n (p.map ω) → a.map n = k.map (J n)) ∧
      ∃ f : E.Domain, E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) f
        (a.map (p.map Y)) (k.map (J (p.map Y))) ∧
        ∀ y, A.mem y (p.map Y) → Entry_d E (a.map y) (k.map (J y)) f := by
  let K := rt_model_l U nU
  let e : FullMap K M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y => by
    change M.mem y a.val ↔ ∃ b : K.Domain, M.mem b.val a.val ∧ b.val = y
    exact ⟨fun h => ⟨⟨y,v_transitive_l I rankU _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  let raw (x : (rt_model_l T₀ nt).Domain) : (rt_model_l (j X₀) nx).Domain :=
    ⟨j x.val,(Elementary.mem h.el x.val X₀).mpr (inside x.val x.property)⟩
  let l (x : (rt_model_l T₀ nt).Domain) : K.Domain := ⟨x.val,v_transitive_l I rankU _ tU _ x.property⟩
  have valueBound x : M.mem (real.map (raw x)) B₀ := by
    obtain ⟨v,vB,xv⟩ := chartFn.2.2 x.val (inside x.val x.property)
    exact ((chartFn.1.2 _ _ _ xv (chartRows x.val (inside x.val x.property))) ▸ vB)
  let r (x : (rt_model_l T₀ nt).Domain) : K.Domain :=
    ⟨real.map (raw x),v_transitive_l I rankU _ bU _ (valueBound x)⟩
  have rval x := right x (r x) rfl
  have below x (hx : M.mem x.val V) : a.map (p.map x) = k.map (J (p.map x)) := by
    have eq : r x = l x := by
      apply Subtype.ext
      have eqR : raw x = (⟨c x.val,tr W wX (c x.val) (cut.inside x.property)⟩ :
          (rt_model_l (j X₀) nx).Domain) := Subtype.ext (cut.fixed h sc rank vt hx).symm
      exact (congrArg real.map eqR).trans (fixedGround x.val x.property)
    exact (left x).trans ((rval x).trans (congrArg ground.map eq)).symm
  have omegaV := ZF.v_ordinal_mem_l I ZM rank omegaBelow
  have omegaEq := below ω omegaV
  have numEq m (hm : A.mem m (p.map ω)) : a.map m = k.map (J m) := by
    obtain ⟨x,hx,rfl⟩ := (p.full ω m).mp hm
    exact below x (v_transitive_l I rank ω.val omegaV x.val hx)
  obtain ⟨f,restr⟩ := ZF.exists_restriction ZM I chart Y.val
  have fU : M.mem f U := v_subset_mem_l I rankU chartU (fun z hz => by
    obtain ⟨x,y,xy⟩ := restr.1 z hz
    obtain ⟨u,xu,uf⟩ := ((restr.2 x y).mp ⟨z,xy,hz⟩).2
    exact kpair_unique_l M ZM.1 xu xy ▸ uf)
  let jF : K.Domain := ⟨f,fU⟩
  have row x (xy : M.mem x Y.val) : Rd_entry_d x (r ⟨x,cut.source _ Y.property _ xy⟩).val f :=
    (restr.2 x _).mpr ⟨xy,chartRows x (inside _ (cut.source _ Y.property _ xy))⟩
  have vmem x (xy : M.mem x Y.val) : M.mem (r ⟨x,cut.source _ Y.property _ xy⟩).val (r Y).val := by
    apply (real.mem (x := raw ⟨x,cut.source _ Y.property _ xy⟩) (a := raw Y)).mpr
    exact (Elementary.mem h.el x Y.val).mpr xy
  have fn : M.IsSetFunctionFromTo I f Y.val (r Y).val := by
    have unique x y z (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z f) : y = z :=
      chartFn.1.2 x y z ((restr.2 _ _).mp xy).2 ((restr.2 _ _).mp xz).2
    exact ⟨⟨restr.1,unique⟩,
      fun x => ⟨fun xy => ⟨_,row x xy⟩,fun ⟨y,xy⟩ => ((restr.2 x y).mp xy).1⟩,
      fun x xy => ⟨_,vmem x xy,row x xy⟩⟩
  have pull : K.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZU)) jF (l Y) (r Y) :=
    fn0_function_l (ZF.modelsKP ZU) ((image_fn0_weak_iff_l (ZF.modelsKP ZU) ZM.1 e.map e.inj e.full).mpr
      (fn0_of_function_l (ZF.modelsKP ZM) fn))
  have push := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    ground.map ground.inj ground.full pull
  refine ⟨omegaEq,numEq,ground.map jF,?_,?_⟩
  · rw [left Y,rval Y]
    exact push
  · intro y hy
    obtain ⟨x,xy,rfl⟩ := (p.full Y y).mp hy
    have re : (⟨x.val,cut.source _ Y.property _ xy⟩ : (rt_model_l T₀ nt).Domain) = x := rfl
    have edg : Entry_d K (l x) (r x) jF :=
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZU)) ZM.1 _ _ _).mpr (re ▸ row x.val xy)
    rw [left x,rval x]
    exact (image_entry_iff_l ground.map ground.inj ground.full (KP.exists_pair (ZF.modelsKP ZU)) ZE.1 _ _ _).mp edg


end NativeChart

/-- Legality of the two evaluated trees, without naming their real trace. -/
def WilsonTreeFields {V : Structure.{v}} (ZV : V.Models ZF)
    (w H Y F P N : V.Domain) : Prop :=
  let J := kp_pair_l (ZF.modelsKP ZV)
  V.IsCartesianProduct J Y w H ∧ Fseq_space_d J w Y F ∧ Tree_d F P ∧ Tree_d F N

theorem WilsonTreeFields.image {V : Structure.{v}} {B : Structure.{b}}
    {ZV : V.Models ZF} {ZB : B.Models ZF} (i : FullMap V B)
    {w H Y F P N : V.Domain} (hw : V.IsOmega w)
    (h : WilsonTreeFields ZV w H Y F P N) :
    WilsonTreeFields ZB (i.map w) (i.map H) (i.map Y) (i.map F) (i.map P) (i.map N) := by
  have hb := image_omega_kp_l i.map i.inj i.full ZV (ZF.modelsKP ZB) hw
  exact ⟨image_product_l (hEN:=ZB.1) (hPN:=KP.exists_pair (ZF.modelsKP ZB)) i.map i.inj i.full h.1,
    image_fseq_l ZV ZB i.map i.inj i.full hw hb h.2.1,
    image_tree_l i.map i.inj i.full h.2.2.1,image_tree_l i.map i.inj i.full h.2.2.2⟩

private theorem checked_via_native_values {M : Structure.{u}} {D : Structure.{v}}
    (Z : M.Models ZF) (ZD : D.Models ZF) (e : FullMap D M)
    {P R z : D.Domain} {G : M.Domain → Prop}
    (i : FullMap (extension_l D ZD P R z (G ∘ e.map)) (extension_l M Z (e.map P) (e.map R) (e.map z) G))
    (keep : ∀ τ x, Qval_d D P R z (G ∘ e.map) τ x →
      Qval_d M (e.map P) (e.map R) (e.map z) G (e.map τ) (i.map x))
    {a x} (g : Gval_d D P R z (G ∘ e.map) a x) :
    Gval_d M (e.map P) (e.map R) (e.map z) G (e.map a) (i.map x) := by
  obtain ⟨p,τ,hp,ck,v⟩ := g
  exact ⟨e.map p,e.map τ,hp,image_check_l e.map e.inj e.full (ZF.modelsKP ZD) Z.1 ck,keep τ x v⟩

private def inRank {M : Structure.{u}} {U : M.Domain}
    {n : Nonempty {x // M.mem x U}} (tr : M.TransitiveSet U) :
    FullMap (rt_model_l U n) M :=
  ⟨Subtype.val,fun _ _ e => Subtype.ext e,fun a y => by
    change M.mem y a.val ↔ ∃ b : (rt_model_l U n).Domain, M.mem b.val a.val ∧ b.val = y
    exact ⟨fun h => ⟨⟨y,tr _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

variable {M : Structure.{u}} {N : Structure.{v}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T X V U θ χ ω : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
variable (seed : UltimateL.CaptureModel.Seed CM CN δ T j s)
variable (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
variable (nX : Nonempty {x // N.mem x (j X)}) (nU : Nonempty {x // M.mem x U})
local_alias "D" => rt_model_l T nT
local_alias "J" => rt_model_l (j T) nJ
local_alias "K" => rt_model_l (j X) nX
local_alias "F" => rt_model_l U nU
variable (CD : D.Models ZFC) (CJ : J.Models ZFC) (ZK : K.Models ZF) (ZF₀ : F.Models ZF)
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "ZJ" => ZFC.models_zf_l CJ
variable {P₀ R₀ Pβ Rβ : D.Domain} (OD₀ : Cond_order_d D P₀ R₀ P₀)
variable (ODβ : Cond_order_d D Pβ Rβ Pβ)
variable {G : M.Domain → Prop} (gen : Generic_d M Pβ.val Rβ.val Pβ.val G)
local_alias "H" => fun (p : (D).Domain) => (D).mem p P₀ ∧ G p.val
local_alias "A" => extension_l D ZD P₀ R₀ P₀ H
local_alias "B" => extension_l D ZD Pβ Rβ Pβ (G ∘ Subtype.val)
local_alias "E" => extension_l M Z Pβ.val Rβ.val Pβ.val G
variable (hα : Generic_d D P₀ R₀ P₀ H)
local_alias "ZA" => preserves_zf_l OD₀ ZD hα
variable {Q S : D.Domain} (p : FullMap D A) (pg : ∀ x, Gval_d D P₀ R₀ P₀ H x (p.map x))
variable {tailG : A.Domain → Prop}
variable (Otail : Cond_order_d A (p.map Q) (p.map S) (p.map Q))
variable (tail : Generic_d A (p.map Q) (p.map S) (p.map Q) tailG)
local_alias "Tail" => extension_l A ZA (p.map Q) (p.map S) (p.map Q) tailG

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include sc rank vt cut nX ZK ZF₀ pg Otail tail gen in
/-- Bounded old-sign comparison in the *actual* upper quotient. The
ordinary regular identity graph is reflected into the two ranks, the
right square and chart are constructed, and every old real is read
using a specific rank name that evaluates to it in the given generic. -/
theorem exact_old_signs_in_actual_raised_quotient
    (hw : M.IsOmega ω) (ωδ : M.mem ω δ) (ωθ : M.mem ω θ) (ωχ : M.mem ω χ)
    (groundT : V_d I θ T) (regularT : M.IsRegularCardinal I θ) (strongT : M.IsStrongLimitCardinal I θ)
    (groundU : V_d I χ U) (regularU : M.IsRegularCardinal I χ) (strongU : M.IsStrongLimitCardinal I χ)
    (TU : M.mem T U) (inX : M.MemberSubset T X)
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tX : N.mem (j T) (j X))
    (wX : N.mem W (j X)) (real : FullMap K M)
    (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (bU : M.mem B₀ U) (chartU : M.mem chart U)
    (ran : ∀ y, M.mem y B₀ ↔ ∃ x, real.map x = y)
    (chartFn : M.IsSetFunctionFromTo I chart X B₀)
    (chartRows : ∀ x (hx : M.mem x X), Rd_entry_d x (real.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart)
    {α β K₀ Kβ : M.Domain} (ordα : M.IsOrdinal α) (incl : M.MemberSubset α β)
    (ordinaryα : Levy Z ω α K₀ P₀.val R₀.val) (ordinaryβ : Levy Z ω β Kβ Pβ.val Rβ.val)
    (pV : M.mem P₀.val V) (rV : M.mem R₀.val V)
    (smallP : M.CardinalLess I P₀.val δ)
    {A₀ : M.Domain} (pow : M.IsPowerSetOf A₀ P₀.val) (atT : M.mem A₀ T)
    (smallA : M.CardinalLess I A₀ δ)
    (iso : Miso_over_d B Tail (Gval_d D Pβ Rβ Pβ (G ∘ Subtype.val))
      (fun x => Gval_d A (p.map Q) (p.map S) (p.map Q) tailG (p.map x)))
    {Y : (D).Domain} {δ' Rr Xr L Fr Tpos Tneg : A.Domain}
    (pair : GroundPair ZA (p.map ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩)
      Rr Xr L (p.map Y) Fr Tpos Tneg)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ'
      (p.map ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩) (p.map Y) Fr Tpos Tneg)
    (sz : A.CardinalLess (kp_pair_l (ZF.modelsKP ZA)) (p.map Q) δ') :
    let jt : (D).Domain → (J).Domain :=
      fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let Target := extension_l J ZJ (jt P₀) (jt R₀) (jt P₀) (Em_generic_d jt H)
    let w : D.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩
    ∃ (g : Generic_d D Pβ Rβ Pβ (G ∘ Subtype.val))
      (_t : Generic_d J (jt P₀) (jt R₀) (jt P₀) (Em_generic_d jt H)),
    let ZB := preserves_zf_l ODβ ZD g
    let OE : Cond_order_d M Pβ.val Rβ.val Pβ.val := image_cond_order_l (ZF.modelsKP ZD) Z.1
      (inRank (n:=nT) (v_transitive_l I groundT)).map (inRank (n:=nT) (v_transitive_l I groundT)).inj
      (inRank (n:=nT) (v_transitive_l I groundT)).full ODβ
    let ZE := preserves_zf_l OE Z gen
    ∃ (jβ : FullMap M E) (i : FullMap A B) (m : FullMap B E) (k : FullMap Target E)
      (lift : A.Domain → Target.Domain),
      (∀ x, Gval_d M Pβ.val Rβ.val Pβ.val G x (jβ.map x)) ∧
      Elementary A Target lift ∧
      (∀ z, m.map (i.map (p.map z)) = jβ.map z.val) ∧
      (∀ z, k.map (lift (p.map z)) = jβ.map
        (real.map ⟨j z.val,(Elementary.mem seed.el z.val X).mpr (inX z.val z.property)⟩)) ∧
      m.map (i.map (p.map w)) = jβ.map ω ∧
      k.map (lift (p.map w)) = jβ.map ω ∧
      WilsonTreeFields ZE (jβ.map ω) (m.map (i.map L)) (m.map (i.map (p.map Y)))
        (m.map (i.map Fr)) (m.map (i.map Tpos)) (m.map (i.map Tneg)) ∧
      WilsonTreeFields ZE (jβ.map ω) (k.map (lift L)) (k.map (lift (p.map Y)))
        (k.map (lift Fr)) (k.map (lift Tpos)) (k.map (lift Tneg)) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d D Pβ Rβ Pβ (G ∘ Subtype.val) τ (i.map x)) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d M Pβ.val Rβ.val Pβ.val G τ.val (m.map (i.map x))) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d M Pβ.val Rβ.val Pβ.val G
        (real.map ⟨j τ.val,(Elementary.mem seed.el τ.val X).mpr (inX τ.val τ.property)⟩)
        (k.map (lift x))) ∧
      ∀ x, Fn0_d (jβ.map ω) (jβ.map ω) x →
        ∃ (τ : (D).Domain) (y : B.Domain),
        Qval_d D Pβ Rβ Pβ (G ∘ Subtype.val) τ y ∧
        Qval_d M Pβ.val Rβ.val Pβ.val G τ.val x ∧ m.map y = x ∧
        let Pos := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZB))
          (i.map (p.map w)) (i.map (p.map w)) (i.map (p.map Y)) (i.map Fr) (i.map t) y
        let Lifted := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (k.map (lift (p.map w))) (k.map (lift (p.map w))) (k.map (lift (p.map Y))) (k.map (lift Fr)) (k.map (lift t)) x
        let Old := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (m.map (i.map (p.map w))) (m.map (i.map (p.map w))) (m.map (i.map (p.map Y)))
          (m.map (i.map Fr)) (m.map (i.map t)) x
        ((Lifted Tpos ↔ Pos Tpos) ∧ (Lifted Tneg ↔ Pos Tneg)) ∧
          ((Lifted Tpos ↔ Old Tpos) ∧ (Lifted Tneg ↔ Old Tneg)) := by
  intro jt Target w
  let eT : FullMap D M := inRank (v_transitive_l I groundT)
  let eU : FullMap F M := inRank (v_transitive_l I groundU)
  let q : F.Domain := ⟨Pβ.val,v_transitive_l I groundU _ TU _ Pβ.property⟩
  let r : F.Domain := ⟨Rβ.val,v_transitive_l I groundU _ TU _ Rβ.property⟩
  let O := image_cond_order_l (ZF.modelsKP ZD) Z.1 eT.map eT.inj eT.full ODβ
  let ZE := preserves_zf_l O Z gen
  have OβU : Cond_order_d F q r q :=
    image_cond_order_reflect_l (ZF.modelsKP ZF₀) Z.1 eU.map eU.inj eU.full O
  obtain ⟨βT,jβ,lβ,m,jβg,mground,_,mkeep,_,capture⟩ :=
    raised_rank_reads_all_real_names CM hw ωθ regularT strongT groundT nT ZD ODβ gen
  obtain ⟨βU,_,_,mU,_,_,_,mUkeep,_,_⟩ :=
    raised_rank_reads_all_real_names CM hw ωχ regularU strongU groundU nU ZF₀ OβU gen
  obtain ⟨Fβ,ordinary,edges⟩ :=
    UltimateL.Sealing.Levy.CheckedRows.initial_embedding CM ordinaryα ordinaryβ ordα incl hw
  have sourceReal z : m.map (lβ.map z) = jβ.map z.val := mground z
  obtain ⟨f,_,regT,edgeT⟩ := literal_regular_inside_rank Z groundT regularT.isLimitOrdinal nT ZD ordinary edges
  obtain ⟨i,keep,_,complete⟩ := wilson_named_pair_on_raised_stage CD OD₀ ODβ βT hα p pg Otail tail
    regT edgeT iso pair bound sz
  let b : FullMap D K := ⟨fun x => ⟨c x.val,tr W wX _ (cut.inside x.property)⟩,
    fun x y eq => Subtype.ext (cut.inj x.property y.property (congrArg Subtype.val eq)),
    fun x y => (cut.at_mem x.property y.val).trans
      ⟨fun ⟨z,hz,zy⟩ => ⟨⟨z,cut.source _ x.property _ hz⟩,hz,Subtype.ext zy⟩,
        fun ⟨z,hz,zy⟩ => ⟨z.val,hz,congrArg Subtype.val zy⟩⟩⟩
  obtain ⟨a,A₁,_,aval,arange⟩ := realized_cut_into_native_rank real ran (v_transitive_l I groundU) bU nU
  have literal x : (a.map (b.map x)).val = x.val := (aval (b.map x)).trans (fixed x.val x.property)
  have regU₀ : Reg_embed_d M (a.map (b.map P₀)).val (a.map (b.map R₀)).val
      (a.map (b.map P₀)).val q.val r.val q.val Fβ := by
    rw [literal P₀,literal R₀]
    exact ordinary
  have edgesU₀ p q : Entry_d M p q Fβ ↔ M.mem p (a.map (b.map P₀)).val ∧ p = q := by
    rw [literal P₀]
    exact edges p q
  obtain ⟨fu,_,regU,edgeU⟩ := literal_regular_inside_rank Z groundU regularU.isLimitOrdinal nU ZF₀ regU₀ edgesU₀
  have filters : ((fun x : (K).Domain =>
      F.mem (a.map x) (a.map (b.map P₀)) ∧ (G ∘ Subtype.val) (a.map x)) ∘ b.map) = H := by
    funext x
    change (M.mem (a.map (b.map x)).val (a.map (b.map P₀)).val ∧ G (a.map (b.map x)).val) = _
    rw [literal x,literal P₀]
    rfl
  have raised := join_seed_checked_right_into_raised_native seed cut sc rank vt nT nJ nX
    ZD ZJ ZK ZF₀ tt tr tX b (fun _ => rfl) a arange OD₀ pV rV smallP pow atT smallA OβU regU edgeU βU
  dsimp only at raised
  rw (config := { transparency := .all }) [filters] at raised
  obtain ⟨target,lift,kU,d,kF,elm,dg,kFg,square,liftNames,rightNames⟩ := raised
  have srcChecks x : d x = p.map x := (dg x).unique_l OD₀ ZD hα (pg x)
  let ground := kF.composed mU
  let k := kU.composed mU
  let raise := i.composed m
  have groundEq x : ground.map x = jβ.map x.val :=
    (checked_via_native_values Z ZF₀ eU mU mUkeep (kFg x)).unique_l O Z gen (jβg x.val)
  have left x : raise.map (p.map x) =
      ground.map (⟨x.val,v_transitive_l I groundU _ TU _ x.property⟩ : (F).Domain) := by
    obtain ⟨c₀,τ,hc,ck,tv⟩ := pg x
    have gv : Gval_d D Pβ Rβ Pβ (G ∘ Subtype.val) x (i.map (p.map x)) := ⟨c₀,τ,hc.2,ck,keep _ _ tv⟩
    exact ((checked_via_native_values Z ZD eT m mkeep gv).unique_l O Z gen (jβg x.val)).trans (groundEq ⟨x.val,v_transitive_l I groundU _ TU _ x.property⟩).symm
  have right x (y : (F).Domain) (hy : y.val =
      real.map ⟨j x.val,(Elementary.mem seed.el x.val X).mpr (inX x.val x.property)⟩) :
      k.map (lift (p.map x)) = ground.map y := by
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    have eq : a.map (u.map (jt x)) = y := Subtype.ext ((aval _).trans hy.symm)
    exact congrArg mU.map ((congrArg (fun v => kU.map (lift v)) (srcChecks x)).symm.trans
      ((square x).trans (congrArg kF.map eq)))
  obtain ⟨om,num,_,chartPresent,rows⟩ := realized_seed_branch_chart_from_native_rank ZE raise k seed
    -- The old source ground checks and the actual larger native chart are now in the same raised quotient.
    cut sc rank vt groundU TU inX tr wX nT nX nU ZF₀ ground real fixed chartU bU chartFn chartRows
    p lift left right (Y:=Y) (ω:=w) ωδ
  let CT := preserves_zfc_l (em_order_l ZD.1 ZJ.1 jt
    (fun φ fc ρ => (elementary_actual_rank_restriction Z (ZFC.models_zf_l CN) seed.el nT nJ φ fc ρ
      (image_env_l jt ρ) (fun _ => rfl)).symm) OD₀) CJ target
  let ZT := ZFC.models_zf_l CT
  let ZB := preserves_zf_l ODβ ZD βT
  have exactSigns := wilson_exact_signs_on_raised_reals ZA CT ZB ZE i m k lift elm pair complete om num chartPresent rows
  have ωleft : m.map (i.map (p.map w)) = jβ.map ω :=
    (left w).trans (groundEq ⟨w.val,v_transitive_l I groundU _ TU _ w.property⟩)
  have ωright : k.map (lift (p.map w)) = jβ.map ω := om.symm.trans ωleft
  have gp := elementary_ground_pair ZA ZT elm pair
  have fields := WilsonTreeFields.image (ZB:=ZE) k gp.1.1
    (show WilsonTreeFields ZT _ _ _ _ _ _ from ⟨gp.2.1,gp.2.2.1,gp.2.2.2.1,gp.2.2.2.2.1⟩)
  have oldFields := WilsonTreeFields.image (ZB:=ZE) raise pair.1.1
    (show WilsonTreeFields ZA _ _ _ _ _ _ from ⟨pair.2.1,pair.2.2.1,pair.2.2.2.1,pair.2.2.2.2.1⟩)
  refine ⟨βT,target,jβ,i,m,k,lift,jβg,elm,
    fun z => (left z).trans (groundEq ⟨z.val,v_transitive_l I groundU _ TU _ z.property⟩),?_,
    ωleft,ωright,ωleft ▸ oldFields,ωright ▸ fields,fun τ x vx => keep x τ vx,
    fun τ x vx => mkeep _ _ (keep x τ vx),?_,fun x hx => ?_⟩
  · intro z
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    let y := a.map (u.map (jt z))
    have eq : y.val = real.map ⟨j z.val,(Elementary.mem seed.el z.val X).mpr (inX z.val z.property)⟩ :=
      (aval _).trans (congrArg real.map (Subtype.ext rfl))
    exact (right z y eq).trans ((groundEq y).trans (congrArg jβ.map eq))
  · intro τ x vx
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    have hb := mUkeep _ _ (rightNames _ _ (liftNames τ x vx))
    change Qval_d M Pβ.val Rβ.val Pβ.val G (a.map (u.map (jt τ))).val (k.map (lift x)) at hb
    have eqτ : (a.map (u.map (jt τ))).val =
        real.map ⟨j τ.val,(Elementary.mem seed.el τ.val X).mpr (inX τ.val τ.property)⟩ :=
      (aval _).trans (congrArg real.map (Subtype.ext rfl))
    rw [eqτ] at hb
    exact hb
  obtain ⟨τ,y,nreal,ty,tx,out⟩ := capture x hx
  have hwkeep : i.map (p.map w) = lβ.map w := m.inj ((left w).trans ((groundEq ⟨w.val,v_transitive_l I groundU _ TU _ w.property⟩).trans (sourceReal w).symm))
  have hωB := image_omega_kp_l i.map i.inj i.full ZA (ZF.modelsKP ZB) pair.1.1
  have hωE := image_omega_kp_l m.map m.inj m.full ZB (ZF.modelsKP ZE) hωB
  have ab := image_product_l (hEN:=ZB.1) (hPN:=KP.exists_pair (ZF.modelsKP ZB)) i.map i.inj i.full pair.2.1
  have fb := image_fseq_l ZA ZB i.map i.inj i.full pair.1.1 hωB pair.2.2.1
  have yr : Fn0_d (i.map (p.map w)) (i.map (p.map w)) y := hwkeep.symm ▸ nreal
  have pull {t} (ht : Tree_d Fr t) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZB)) (i.map (p.map w)) (i.map (p.map w))
        (i.map (p.map Y)) (i.map Fr) (i.map t) y ↔
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (m.map (i.map (p.map w))) (m.map (i.map (p.map w)))
        (m.map (i.map (p.map Y))) (m.map (i.map Fr)) (m.map (i.map t)) (m.map y) :=
    ⟨Tp_projection_d.image_l ZB ZE m.map m.inj m.full ab,
      tp_projection_reflect_l ZB ZE m.map m.inj m.full hωB hωE
        (ZFC.dc_l (kp_pair_l (ZF.modelsKP ZB)) (preserves_zfc_l ODβ CD βT) hωB) ab fb
        (image_tree_l i.map i.inj i.full ht) (fn0_function_l (ZF.modelsKP ZB) yr)⟩
  refine ⟨τ,y,ty,tx,out,?_⟩
  rw [← out]
  obtain ⟨pos,neg⟩ := exactSigns y yr
  exact ⟨⟨pos,neg⟩,pos.trans (pull pair.2.2.2.1),neg.trans (pull pair.2.2.2.2.1)⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include sc rank vt cut nX ZK ZF₀ pg gen in
/-- A single genuine bounded ordinary collapse step. The Wilson native
pair needs no independently posited tail forcing, tail generic, smallness
hypothesis or product isomorphism. The lifted trees are evaluated by
the very same realized ground names at every such step. -/
theorem named_old_signs_at_bounded_prefix
    (hw : M.IsOmega ω) (ωδ : M.mem ω δ) (ωθ : M.mem ω θ) (ωχ : M.mem ω χ)
    (groundT : V_d I θ T) (regularT : M.IsRegularCardinal I θ) (strongT : M.IsStrongLimitCardinal I θ)
    (groundU : V_d I χ U) (regularU : M.IsRegularCardinal I χ) (strongU : M.IsStrongLimitCardinal I χ)
    (TU : M.mem T U) (inX : M.MemberSubset T X)
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tX : N.mem (j T) (j X))
    (wX : N.mem W (j X)) (real : FullMap K M)
    (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (bU : M.mem B₀ U) (chartU : M.mem chart U)
    (ran : ∀ y, M.mem y B₀ ↔ ∃ x, real.map x = y)
    (chartFn : M.IsSetFunctionFromTo I chart X B₀)
    (chartRows : ∀ x (hx : M.mem x X), Rd_entry_d x (real.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart)
    {α β K₀ Kβ : D.Domain} (ordα : M.IsOrdinal α.val) (incl : M.MemberSubset α.val β.val)
    (δT : M.mem δ T) (βδ : M.mem β.val δ)
    (ordinaryα : Levy Z ω α.val K₀.val P₀.val R₀.val) (ordinaryβ : Levy Z ω β.val Kβ.val Pβ.val Rβ.val)
    (pV : M.mem P₀.val V) (rV : M.mem R₀.val V)
    {Y : (D).Domain} {Rr Xr L Fr Tpos Tneg : A.Domain}
    (pair : GroundPair ZA (p.map ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩)
      Rr Xr L (p.map Y) Fr Tpos Tneg)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) (p.map ⟨δ,δT⟩)
      (p.map ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩) (p.map Y) Fr Tpos Tneg) :
    let jt : (D).Domain → (J).Domain :=
      fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let Target := extension_l J ZJ (jt P₀) (jt R₀) (jt P₀) (Em_generic_d jt H)
    let w : D.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩
    ∃ (g : Generic_d D Pβ Rβ Pβ (G ∘ Subtype.val))
      (_t : Generic_d J (jt P₀) (jt R₀) (jt P₀) (Em_generic_d jt H)),
    let ZB := preserves_zf_l ODβ ZD g
    let OE : Cond_order_d M Pβ.val Rβ.val Pβ.val := image_cond_order_l (ZF.modelsKP ZD) Z.1
      (inRank (n:=nT) (v_transitive_l I groundT)).map (inRank (n:=nT) (v_transitive_l I groundT)).inj
      (inRank (n:=nT) (v_transitive_l I groundT)).full ODβ
    let ZE := preserves_zf_l OE Z gen
    ∃ (jβ : FullMap M E) (i : FullMap A B) (m : FullMap B E) (k : FullMap Target E)
      (lift : A.Domain → Target.Domain),
      (∀ x, Gval_d M Pβ.val Rβ.val Pβ.val G x (jβ.map x)) ∧
      Elementary A Target lift ∧
      (∀ z, m.map (i.map (p.map z)) = jβ.map z.val) ∧
      (∀ z, k.map (lift (p.map z)) = jβ.map
        (real.map ⟨j z.val,(Elementary.mem seed.el z.val X).mpr (inX z.val z.property)⟩)) ∧
      m.map (i.map (p.map w)) = jβ.map ω ∧
      k.map (lift (p.map w)) = jβ.map ω ∧
      WilsonTreeFields ZE (jβ.map ω) (m.map (i.map L)) (m.map (i.map (p.map Y)))
        (m.map (i.map Fr)) (m.map (i.map Tpos)) (m.map (i.map Tneg)) ∧
      WilsonTreeFields ZE (jβ.map ω) (k.map (lift L)) (k.map (lift (p.map Y)))
        (k.map (lift Fr)) (k.map (lift Tpos)) (k.map (lift Tneg)) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d D Pβ Rβ Pβ (G ∘ Subtype.val) τ (i.map x)) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d M Pβ.val Rβ.val Pβ.val G τ.val (m.map (i.map x))) ∧
      (∀ τ x, Qval_d D P₀ R₀ P₀ H τ x → Qval_d M Pβ.val Rβ.val Pβ.val G
        (real.map ⟨j τ.val,(Elementary.mem seed.el τ.val X).mpr (inX τ.val τ.property)⟩)
        (k.map (lift x))) ∧
      ∀ x, Fn0_d (jβ.map ω) (jβ.map ω) x →
        ∃ (τ : (D).Domain) (y : B.Domain),
        Qval_d D Pβ Rβ Pβ (G ∘ Subtype.val) τ y ∧
        Qval_d M Pβ.val Rβ.val Pβ.val G τ.val x ∧ m.map y = x ∧
        let Pos := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZB))
          (i.map (p.map w)) (i.map (p.map w)) (i.map (p.map Y)) (i.map Fr) (i.map t) y
        let Lifted := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (k.map (lift (p.map w))) (k.map (lift (p.map w))) (k.map (lift (p.map Y))) (k.map (lift Fr)) (k.map (lift t)) x
        let Old := fun (t : A.Domain) => Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (m.map (i.map (p.map w))) (m.map (i.map (p.map w))) (m.map (i.map (p.map Y)))
          (m.map (i.map Fr)) (m.map (i.map t)) x
        ((Lifted Tpos ↔ Pos Tpos) ∧ (Lifted Tneg ↔ Pos Tneg)) ∧
          ((Lifted Tpos ↔ Old Tpos) ∧ (Lifted Tneg ↔ Old Tneg)) := by
  let r : FullMap D M := inRank (v_transitive_l I groundT)
  let w : D.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩
  let d : D.Domain := ⟨δ,δT⟩
  obtain ⟨v,hv⟩ := ZF.exists_omega ZD
  have vEq : v = w := r.inj ((image_omega_kp_l r.map r.inj r.full ZD (ZF.modelsKP Z) hv).eq_l Z.1 hw)
  have hwD : D.IsOmega w := vEq ▸ hv
  have oα := (image_ordinal_kp_iff_l r.map r.inj r.full (ZF.modelsKP ZD) (ZF.modelsKP Z)).mpr (show M.IsOrdinal (r.map α) from ordα)
  have ab : D.MemberSubset α β := fun z hz => incl z.val hz
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible CM sc
  have card := KP.kp_cardinal_reflect_l (ZF.modelsKP ZD) (ZF.modelsKP Z) r.map r.inj r.full
    (a:=d) reg.isCardinal
  have strictly {b : M.Domain} (bv : M.mem b V) : M.CardinalLess I b δ := by
    obtain ⟨ν,νδ,⟨f,inj⟩⟩ := ZFC.inaccessible_member_small_l CM hw ωδ reg sl rank bv
    obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset νδ)
    refine ⟨ZF.exists_compositionInjection Z I inj inc,fun eq => ?_⟩
    obtain ⟨_,back⟩ := eq.symm Z I
    exact ZF.cardinal_not_le_member_l I Z reg.isCardinal νδ (ZF.exists_compositionInjection Z I back.1 inj)
  obtain ⟨A₀,pow⟩ := ZF.exists_powerSet Z P₀.val
  have av := v_power_mem_l I rank reg.isLimitOrdinal pV pow
  have atT := v_transitive_l I groundT V vt A₀ av
  obtain ⟨Q,S,tail,small,Ht,gt,iso,_⟩ := OrdinaryTailProof.bounded_native_tail CD Z r hα p pg
    (δ:=d) (w:=w) (α:=α) (β:=β) (K₀:=K₀) (K:=Kβ) (P:=Pβ) (U:=Rβ) (G:=G)
    hwD ωδ βδ oα ab ordinaryα ordinaryβ gen card
  have O := image_cond_order_l (ZF.modelsKP ZD) ZA.1 p.map p.inj p.full (tail.poset CD)
  exact exact_old_signs_in_actual_raised_quotient seed cut sc rank vt nT nJ nX nU CD CJ ZK ZF₀
    OD₀ ODβ gen hα p pg O gt hw ωδ ωθ ωχ groundT regularT strongT groundU regularU strongU
    TU inX tt tr tX wX real fixed bU chartU ran chartFn chartRows ordα incl ordinaryα ordinaryβ
    pV rV (strictly pV) pow atT (strictly av) iso pair bound small

#print axioms named_old_signs_at_bounded_prefix

#print axioms exact_old_signs_in_actual_raised_quotient
end UltimateL.Intro.WeakCollapse
