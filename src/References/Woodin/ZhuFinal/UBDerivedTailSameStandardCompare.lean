import UBDerivedCofinalWoodinTail
import UBDerivedLevyAllBoundedReals
import ColumnZhuFullRealEquality
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KX" => ZF.modelsKP ZX
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

include CW ZX in
/-- Any strictly increasing actual ω-sequence of uncountable cardinals cofinal
in the SAME λ presents the SAME standard collapse extension,
with its canonical symmetric Rstar. The native product generic is
pulled from the given standard filter; no independent full collapse
generic or same-real assumption is used. -/
theorem vp_native_product_same_standard_compare (j:FullMap W X)
    {w lam Kp P' L':W.Domain}{f:X.Domain}
    (hw:W.IsOmega w)(_ol:W.IsOrdinal lam)(high:Levy Z w lam Kp P' L')
    (gen:Generic_d W P' L' P' (fun q=>X.mem (j.map q) f))
    (r:FullMap (extension_l W Z P' L' P' (fun q=>X.mem (j.map q) f)) X)
    (rg:∀a y,Gval_d W P' L' P' (fun q=>X.mem (j.map q) f) a y→r.map y=j.map a)
    {Rstar:(extension_l W Z P' L' P' (fun q=>X.mem (j.map q) f)).Domain}
    (bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam f x)
    {A V P L:W.Domain}
    (af:W.IsSetFunctionFromTo J A w V)
    (inc:∀i n κ δ,W.mem i n→Rd_entry_d i κ A→Rd_entry_d n δ A→W.mem κ δ)
    (sup:∀ξ,W.mem ξ lam↔∃i κ,W.mem i w∧Rd_entry_d i κ A∧W.mem ξ κ)
    (big:∀i κ,Rd_entry_d i κ A→W.IsUncountableCardinal J w κ)
    (prod:Fp_product_d Z w A P L):
    ∃G:X.Domain,X.MemberSubset G (j.map P)∧
      ∃(_gen0:Generic_d W P L P (fun q=>X.mem (j.map q) G)),
        let Y0:=extension_l W Z P L P (fun q=>X.mem (j.map q) G)
        let Y:=extension_l W Z P' L' P' (fun q=>X.mem (j.map q) f)
        ∃t:FullMap Y0 Y,Function.Surjective t.map∧
          (∀a v v',Gval_d W P L P (fun q=>X.mem (j.map q) G) a v→
            Gval_d W P' L' P' (fun q=>X.mem (j.map q) f) a v'→t.map v=v')∧
          (∃T U Q S B LB L1 F1 F2 F3 F0,
            VpStandardComparison CW w A P L lam T U Q S B LB Kp P' L1 F1 F2 F3 F0∧
            ∀q,X.mem (j.map q) f↔Push_generic_d P' L1 F0 (fun p=>X.mem (j.map p) G) q)∧
          ∃σ R0,Rp_name_d Z w A P σ∧Qval_d W P L P (fun q=>X.mem (j.map q) G) σ R0∧
            t.map R0=Rstar:=by
  obtain ⟨lam1,T,U,Q,S,B,LB,K1,P1,L1,F1,F2,F3,F,comp⟩:=vp_standard_levy CW hw af big inc prod
  have le:lam1=lam:=Z.1.eq_of_same_members _ _ fun a=>(comp.supremum a).trans (sup a).symm
  subst lam1
  have ke:K1=Kp:=Z.1.eq_of_same_members _ _ fun a=>(comp.native.positions a).trans (high.positions a).symm
  subst K1
  have pe:P1=P':=Z.1.eq_of_same_members _ _ fun a=>(comp.native.conditions a).trans (high.conditions a).symm
  subst P1
  have rel p q (_:W.mem p P') (_:W.mem q P'):Entry_d W p q L1↔Entry_d W p q L':=
    (comp.native.order p q).trans (high.order p q).symm
  let H:=fun q:W.Domain=>X.mem (j.map q) f
  have gen1:Generic_d W P' L1 P' H:=(generic_order_l rel H).mpr gen
  let O:=prod.order_l Z
  let O1:=Levy.poset Z comp.native
  let OY:=Levy.poset Z high
  let Y:=extension_l W Z P' L' P' H
  let ZY:=preserves_zf_l OY Z gen
  let Y1:=extension_l W Z P' L1 P' H
  let G0:=Pull_generic_d W F H
  obtain ⟨p,pg⟩:=gen1.inhabited
  have denseHit:∃q,G0 q:=(comp.fullMap.regular_l O1).dense_hit_l Z O1 gen1 pg
    (fun q hq=>comp.fullMap.dense q hq.1 hq.2.1)
  have gen0:Generic_d W P L P G0:=reg_generic_l O O1 Z (comp.fullMap.regular_l O1) gen1 denseHit
  let Y0:=extension_l W Z P L P G0
  let Z0:=preserves_zf_l O Z gen0
  have iso0:=comp.fullMap.ground_l Z O O1 gen1
  have iso1:=extension_order_congr_l Z (z:=P') (G:=H) rel
  obtain ⟨tf,tm,ti,to,tg⟩:=iso0.trans_l iso1
  let t:FullMap Y0 Y:=⟨tf,ti,fun a y=>by
    obtain ⟨b,rfl⟩:=to y
    exact (tm b a).symm.trans ⟨fun h=>⟨b,h,rfl⟩,fun ⟨c,h,eq⟩=>ti eq ▸ h⟩⟩
  let s:=t.composed r
  have sg a y (hy:Gval_d W P L P G0 a y):s.map y=j.map a:=rg a _ ((tg a y).mp hy)
  obtain ⟨b,bg⟩:=gen0.inhabited
  obtain ⟨k0,checks,kfull,ki⟩:=check_map_l O Z gen0 bg
  let k:FullMap W Y0:=⟨k0,ki,kfull⟩
  have kg a:Gval_d W P L P G0 a (k.map a):=
    (gval_check_map_l O Z gen0 bg k0 checks a (k0 a)).mpr rfl
  obtain ⟨Gv,Gread,_⟩:=gen0.value_set_l Z O k.map kg
  let G:X.Domain:=s.map Gv
  have readG q:X.mem (j.map q) G↔G0 q:=by
    rw [←sg q _ (kg q)]
    exact s.mem.trans ⟨fun h=>by
      obtain ⟨p,pg,eq⟩:=(Gread (k.map q)).mp h
      exact k.inj eq ▸ pg,fun h=>(Gread (k.map q)).mpr ⟨q,h,rfl⟩⟩
  have gs:X.MemberSubset G (j.map P):=by
    intro y yg
    obtain ⟨q,qg,rfl⟩:=(s.full Gv y).mp yg
    obtain ⟨p,pg,rfl⟩:=(Gread q).mp qg
    exact (sg p _ (kg p)).symm ▸ j.mem.mpr (gen0.proper p pg).1
  have EqG:(fun q=>X.mem (j.map q) G)=G0:=funext fun q=>propext (readG q)
  obtain ⟨a,aP,top⟩:=Levy.top Z hw comp.native
  have localMap:Dmap_at_d P L P P' L1 P' F a:=
    ⟨comp.fullMap.regular_l O1,comp.fullMap.functional,
      fun p q pq=>⟨(comp.fullMap.domain p q pq).2.1,(comp.fullMap.domain p q pq).2.2,
        top q (comp.fullMap.domain p q pq).2.1⟩,
      fun q hq=>comp.fullMap.dense q hq.1 hq.2.1⟩
  have aH:H a:=gen1.upward p a pg aP (top p (gen1.proper p pg).1)
  have pushEq:Push_generic_d P' L1 F G0=H:=localMap.push_pull_l Z O1 gen1 aH
  have readf:∀q,X.mem (j.map q) f↔Push_generic_d P' L1 F (fun p=>X.mem (j.map p) G) q:=by
    intro q;rw [EqG,pushEq]
  have genG:Generic_d W P L P (fun q=>X.mem (j.map q) G):=EqG.symm ▸ gen0
  have sameReal:=vp_standard_all_bounded_reals CW ZX j hw af big inc prod comp genG readf
  have named:=vp_rp_named_real_image Z ZX j hw af prod gs genG
  rw [EqG] at named
  obtain ⟨s0,sg0,σ,R0,rp,rv0,rs⟩:=named
  have R0image:s0.map R0=r.map Rstar:=ZX.1.eq_of_same_members _ _ fun x=>
    (rs x).trans ((sameReal x).trans (bounded x).symm)
  obtain ⟨R1,rv1,read⟩:=rp.value_l Z hw af prod gen0
  have eR:=qval_unique_l rv1 rv0
  subst R1
  -- These two actual full maps agree on all literal natural numbers,
  -- so they agree on every real graph and on this real-set carrier.
  have pins a (aw:Y0.mem a (k.map w)):s.map a=s0.map a:=by
    obtain ⟨n,nw,rfl⟩:=(k.full w a).mp aw
    exact (sg n _ (kg n)).trans (sg0 n _ (kg n)).symm
  have sameRealVal a (ar:Y0.mem a R0):s.map a=s0.map a:=
    zhu_full_function_equal Z0 ZX s s0 ((read a).mp ar |>.function_l Z hw af prod gen0 k.map kg) pins pins
  have sameR:s.map R0=s0.map R0:=ZX.1.eq_of_same_members _ _ fun x=>by
    constructor
    · intro hx
      obtain ⟨a,ar,rfl⟩:=(s.full R0 x).mp hx
      exact (sameRealVal a ar).symm ▸ s0.mem.mpr ar
    · intro hx
      obtain ⟨a,ar,rfl⟩:=(s0.full R0 x).mp hx
      exact sameRealVal a ar ▸ s.mem.mpr ar
  have same:t.map R0=Rstar:=r.inj (sameR.trans R0image)
  have both:∀a v v',Gval_d W P L P G0 a v→Gval_d W P' L' P' H a v'→t.map v=v':=
    fun a v v' vv vv'=>Gval_d.unique_l OY Z gen ((tg a v).mp vv) vv'
  refine ⟨G,gs,?_⟩
  rw [EqG]
  exact ⟨gen0,t,to,both,⟨T,U,Q,S,B,LB,L1,F1,F2,F3,F,comp,fun q=>by rw [pushEq]⟩,σ,R0,rp,rv0,same⟩

#print axioms vp_native_product_same_standard_compare
end UltimateL.HODSeat.RelativeDegree.Vopenka
