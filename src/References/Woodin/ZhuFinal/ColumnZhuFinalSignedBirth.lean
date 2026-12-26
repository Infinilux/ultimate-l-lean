import ColumnZhuBornHomFullSigns
import ColumnZhuBornLambdaHom
import UltimateL_WoodinGHOrdinalTreeTrace
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure UltimateL.Intro.RankMarker
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P L:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P L P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
include CW ZX in
/-- A genuine isomorphism of the residual collapse preserves the
literal original born pair, including new tree subsets and both signs.
The checked commutation is only for the original ground; arbitrary
new-object coherence is neither assumed nor used. -/
theorem zhu_born_hom_of_iso_signed
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P L)(gen:Generic_d W P L P G)
    (eg:∀a,Gval_d W P L P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P L P G a y→r.map y=j.map a)
    {A R:E.Domain}(sub:E.MemberSubset A R)
    (real:∀x,X.mem x (r.map R)→Fn0_d (j.map w) (j.map w) x)
    (bounded:∀x,X.mem x (r.map R)↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage)
    {Y':Structure.{0}}(ZY':Y'.Models ZF)(u:FullMap s.model Y')
    (t:FullMap Y' E)(onto:Function.Surjective t.map)
    (comm:∀a,t.map (u.map (s.j.map a))=e.map a)
    {R':Y'.Domain}(rs:t.map R'=R)
    {B F T S:s.model.Domain}
    (pair:s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) B (s.j.map w) (s.j.map lam))
    (fs:Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) B F)
    (tt:Tree_d F T)(st:Tree_d F S)
    (comp:∀Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) B F T S)
    (signed:∀y:Y'.Domain,Y'.mem y R'→
      let J':=kp_pair_l (ZF.modelsKP ZY')
      (Tp_projection_d J' (u.map (s.j.map w)) (u.map (s.j.map w)) (u.map B) (u.map F) (u.map T) y↔E.mem (t.map y) A)∧
      (Tp_projection_d J' (u.map (s.j.map w)) (u.map (s.j.map w)) (u.map B) (u.map F) (u.map S) y↔¬E.mem (t.map y) A)):
    VpSymmetricHomWitness CW (w:=w) (lam:=lam) j e (r.map A) (r.map R) r:=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  let ZS:=ZFC.models_zf_l s.zfc
  obtain ⟨B0,F0,p0,f0,be,fe⟩:=zhu_born_lambda_frame CW j e hw s pair fs
  have tt0:Tree_d (s.j.map F0) T:=fe.symm ▸ tt
  have st0:Tree_d (s.j.map F0) S:=fe.symm ▸ st
  have c0:∀Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP ZS)) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) (s.j.map B0) (s.j.map F0) T S:=by
    simpa only [be,fe] using comp
  apply zhu_born_hom_of_full_signs CW ZX j e hw ol high gen eg r rg
    ((image_subset_iff_l r.map r.inj r.full).mpr sub) real bounded s ol p0 f0 tt0 st0 c0
  intro y yr
  obtain ⟨y',rfl⟩:=onto y
  have yR:Y'.mem y' R':=t.mem.mp (rs.symm ▸ r.mem.mp yr)
  obtain ⟨yes,no⟩:=signed y' yR
  have cT:t.map (u.map T)=s.i.map T:=
    zhu_checked_subset_agreement ZE s.j (u.composed t) s.i (fun a=>(comm a).trans (s.square a).symm) tt0.1
  have cS:t.map (u.map S)=s.i.map S:=
    zhu_checked_subset_agreement ZE s.j (u.composed t) s.i (fun a=>(comm a).trans (s.square a).symm) st0.1
  have cB:t.map (u.map B)=e.map B0:=be ▸ comm B0
  have cF:t.map (u.map F)=e.map F0:=fe ▸ comm F0
  have hwS:=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  have hwY:=image_omega_kp_l u.map u.inj u.full ZS (ZF.modelsKP ZY') hwS
  have hwE:=image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have olS:=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZS) s.j.map s.j.inj s.j.full).mp ol
  have olY:=(KP.kp_ord_image_l (ZF.modelsKP ZS) (ZF.modelsKP ZY') u.map u.inj u.full).mp olS
  have pY:=image_product_l (hEN:=ZY'.1) (hPN:=KP.exists_pair (ZF.modelsKP ZY')) u.map u.inj u.full pair
  have fY:=image_fseq_l ZS ZY' u.map u.inj u.full hwS hwY fs
  have fE:=image_fseq_l Z ZE e.map e.inj e.full hw hwE f0
  have fE':Fseq_space_d (kp_pair_l (ZF.modelsKP ZE)) (t.map (u.map (s.j.map w))) (t.map (u.map B)) (e.map F0):=by
    rw [comm w,cB]
    exact fE
  have proj {V:s.model.Domain}(tr:Tree_d F V):
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZY')) (u.map (s.j.map w)) (u.map (s.j.map w)) (u.map B) (u.map F) (u.map V) y' ↔
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map B0) (e.map F0) (t.map (u.map V)) (t.map y'):=by
    have h:=gh_ordinal_tree_projection_absolute ZY' ZE t hwY olY pY fY fE' (image_tree_l u.map u.inj u.full tr) (x:=y')
    simpa only [comm w,cB] using h
  exact ⟨(cT ▸ (proj tt)).symm.trans (yes.trans r.mem.symm),
    (cS ▸ (proj st)).symm.trans (no.trans (not_congr r.mem.symm))⟩

#print axioms zhu_born_hom_of_iso_signed
end UltimateL.HODSeat.RelativeDegree.Vopenka
