import UBDerivedNativeBornStandardStage
import UBDerivedTailSameStandardBig
import ColumnZhuBornTailFactorReceipt
import ColumnZhuStandardStageCardinals
import ColumnZhuActualIsoLiftValues
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M X:Structure.{0}} (CM:M.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000

theorem zhu_residual_full_inverse {E F:Structure.{0}} (h:FullMap E F)(onto:Function.Surjective h.map):
    ∃ g:FullMap F E,Function.Surjective g.map∧∀x,g.map (h.map x)=x:=by
  classical
  obtain ⟨f,right⟩:=Classical.axiomOfChoice onto
  have left x:f (h.map x)=x:=h.inj (right (h.map x))
  let g:FullMap F E:=⟨f,fun a b e=>(right a).symm.trans ((congrArg h.map e).trans (right b)),fun a y=>by
    exact ⟨fun hy=>⟨h.map y,(right a) ▸ h.mem.mpr hy,left y⟩,
      fun ⟨x,hx,eq⟩=>eq ▸ h.mem.mp ((right x).symm ▸ (right a).symm ▸ hx)⟩⟩
  exact ⟨g,fun x=>⟨h.map x,left x⟩,left⟩

include CM ZX in
/-- Actual native tail generic above the actual born prefix, obtained
from its matching standard-stage residual and transported through the
literal low-stage isomorphism. Both the checked ground and the whole
symmetric real union are preserved. -/
theorem zhu_born_native_tail_factor
    {w lam η P R K Pstd Lstd η' U' P' L':M.Domain}{F:X.Domain}(j:FullMap M X)
    (hw:M.IsOmega w)(inf:M.IsInfiniteCardinal I w lam)
    (high:Levy Z w lam K Pstd Lstd)
    (hg:Generic_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F))
    (u:FullMap M (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)))
    (ug:∀a,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F) a (u.map a))
    (r:FullMap (extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)) X)
    (rg:∀a y,Gval_d M Pstd Lstd Pstd (fun p=>X.mem (j.map p) F) a y→r.map y=j.map a)
    {Rstar y:(extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)).Domain}
    (bounded:∀x,X.mem x (r.map Rstar)↔VpNativeBoundedReal Z j w lam F x)
    {G:M.Domain→Prop}(p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CM u)
    (iso:Miso_over_d (ZhuBornModel CM p) s.model
      (Gval_d M p.C p.S p.C (fun q=>M.mem q p.C∧G q))
      (Gval_d M s.P₀ s.R₀ s.P₀ (fun q=>M.mem q s.P₀∧X.mem (j.map q) F)))
    (cof:∀α,M.mem α lam→∃κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal I κ∧M.IsStrongLimitCardinal I κ)
    (fa:M.IsSetFunctionFromTo I η' w U')
    (inc:∀i n κ δ,M.mem i n→Rd_entry_d i κ η'→Rd_entry_d n δ η'→M.mem κ δ)
    (sup:∀ξ,M.mem ξ lam↔∃i κ,M.mem i w∧Rd_entry_d i κ η'∧M.mem ξ κ)
    (wood:∀i δ,Rd_entry_d i δ η'→Woodin_d I δ)
    (above:∀i δ,Rd_entry_d i δ η'→M.mem s.α δ)
    (prod:Fp_product_d Z w η' P' L'):
    Nonempty (ZhuBornTailFactor CM p η' P' L' Rstar):=by
  let Y:=extension_l M Z Pstd Lstd Pstd (fun p=>X.mem (j.map p) F)
  let S:=s.model
  let ZS:=ZFC.models_zf_l s.zfc
  let N:=ZhuBornModel CM p
  let ZN:=ZhuBornZF CM p
  have wh:S.IsOmega (s.j.map w):=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  have ol:=inf.1.1
  have olS:S.IsOrdinal (s.j.map lam):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZS) s.j.map s.j.inj s.j.full).mp ol
  obtain ⟨_,choose⟩:=zhu_standard_stage_cofinal_cardinals CM s hw inf cof
  obtain ⟨κ,a,_,_,_,aκ,_,big,succ,al⟩:=choose s.α s.lt
  obtain ⟨K1,P1,L1,lv,F1,k0,comm,g1,t,onto,tg,bd⟩:=
    zhu_born_standard_residual CM ZX j u hw ol high hg ug r rg s bounded big (s.j.mem.mpr aκ) succ al
  let kX:=k0.composed r
  let tr:=t.composed r
  have trg a y hy:tr.map y=kX.map a:=congrArg r.map (tg a y hy)
  obtain ⟨R1,R1e⟩:=onto Rstar
  have bounded1 x:X.mem x (tr.map R1)↔VpNativeBoundedReal ZS kX (s.j.map w) (s.j.map lam) F1 x:=
    (show X.mem x (r.map (t.map R1))↔_ from R1e ▸ Iff.rfl).trans (bd x)
  have faS:=image_function_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full fa
  let entry:=image_entry_iff_l s.j.map s.j.inj s.j.full (KP.exists_pair (ZF.modelsKP Z)) ZS.1
  have pull {i d:S.Domain}(id:Rd_entry_d i d (s.j.map η')):∃i0 d0, i=s.j.map i0∧d=s.j.map d0∧Rd_entry_d i0 d0 η':=by
    obtain ⟨b,kp,br⟩:=id
    obtain ⟨b0,bη,rfl⟩:=(s.j.full η' b).mp br
    obtain ⟨i0,d0,pair,ie,de⟩:=image_kpair_pull_l (ZF.modelsKP Z) ZS.1 s.j.map s.j.inj s.j.full kp
    exact ⟨i0,d0,ie.symm,de.symm,b0,pair,bη⟩
  have incS i n κ δ (in':S.mem i n)(ik:Rd_entry_d i κ (s.j.map η'))(nd:Rd_entry_d n δ (s.j.map η')):S.mem κ δ:=by
    obtain ⟨i0,k0,rfl,rfl,ik0⟩:=pull ik
    obtain ⟨n0,d0,rfl,rfl,nd0⟩:=pull nd
    exact s.j.mem.mpr (inc i0 n0 k0 d0 (s.j.mem.mp in') ik0 nd0)
  have supS ξ:S.mem ξ (s.j.map lam)↔∃i κ,S.mem i (s.j.map w)∧Rd_entry_d i κ (s.j.map η')∧S.mem ξ κ:=by
    constructor
    · intro h
      obtain ⟨ξ0,ξl,rfl⟩:=(s.j.full lam ξ).mp h
      obtain ⟨i,κ,iw,ik,ξκ⟩:=(sup ξ0).mp ξl
      exact ⟨s.j.map i,s.j.map κ,s.j.mem.mpr iw,(entry i κ η').mp ik,s.j.mem.mpr ξκ⟩
    · rintro ⟨i,κ,iw,ik,ξκ⟩
      obtain ⟨i0,k0,rfl,rfl,ik0⟩:=pull ik
      obtain ⟨ξ0,ξk,rfl⟩:=(s.j.full k0 ξ).mp ξκ
      exact s.j.mem.mpr ((sup ξ0).mpr ⟨i0,k0,s.j.mem.mp iw,ik0,ξk⟩)
  have bigS i δ (id:Rd_entry_d i δ (s.j.map η')):S.IsUncountableCardinal (kp_pair_l (ZF.modelsKP ZS)) (s.j.map w) δ:=by
    obtain ⟨i0,d0,rfl,rfl,id0⟩:=pull id
    obtain ⟨w0,V0,hw0,ww,reg,str,_,_⟩:=wood i0 d0 id0
    have wδ:M.mem w d0:=(hw0.eq_l Z.1 hw) ▸ ww
    obtain ⟨regS,_⟩:=zhu_standard_stage_inacc_preserved CM s hw wδ (above _ _ id0) reg str
    exact ⟨regS.isCardinal,s.j.mem.mpr wδ⟩
  have pd:=prod.ground_image_l Z ZS s.j.map s.j.inj s.j.full hw wh fa
  obtain ⟨GS,_,gs,tS,toS,checks,σ,R0,rp,rv,rs⟩:=
    vp_native_product_same_standard_real_big s.zfc ZX kX wh olS lv g1 tr trg bounded1 faS incS supS bigS pd
  let ES:=extension_l S ZS (s.j.map P') (s.j.map L') (s.j.map P') (fun q=>X.mem (kX.map q) GS)
  let OS:=pd.order_l ZS
  let ts:=tS.composed t
  have tsonto:Function.Surjective ts.map:=onto.comp toS
  have tsR:ts.map R0=Rstar:=(congrArg t.map rs).trans R1e
  obtain ⟨b,bg⟩:=gs.inhabited
  obtain ⟨e0',ck,ef,ei⟩:=check_map_l OS ZS gs bg
  let e0:FullMap S ES:=⟨e0',ei,ef⟩
  have e0g a:Gval_d S (s.j.map P') (s.j.map L') (s.j.map P') (fun q=>X.mem (kX.map q) GS) a (e0.map a):=
    (gval_check_map_l OS ZS gs bg e0' ck a (e0' a)).mpr rfl
  have allS a:ts.map (e0.map a)=k0.map a:=by
    obtain ⟨v,vv⟩:=gval_exists_l ZS g1 a
    exact (congrArg t.map (checks _ _ _ (e0g a) vv)).trans (tg _ _ vv)
  obtain ⟨f,fo,over⟩:=zhu_residual_iso_full iso.symm_l
  have pin a:f.map (s.j.map a)=p.j.map a:=Gval_d.unique_l (p.stage.stage.order_l Z) Z p.g ((over _ _).mp (s.ground a)) (p.ground a)
  have elem:Pe_d f.map:=fun φ _ ρ=>formula_image_l f.map fo (fun _ _=>f.mem.symm) φ ρ
  have rpN:Rp_name_d ZN (p.j.map w) (p.j.map η') (p.j.map P') (f.map σ):=
    (pin w) ▸ (pin η') ▸ (pin P') ▸ rp_name_image_l ZS ZN f.map elem rp
  have step:=zhu_actual_iso_lift_values ZS ZN f fo OS gs
  rw [pin P',pin L'] at step
  obtain ⟨gn,h,ho,_,val,gv⟩:=step
  let H:=Em_generic_d f.map (fun q=>X.mem (kX.map q) GS)
  let EN:=extension_l N ZN (p.j.map P') (p.j.map L') (p.j.map P') H
  have hpin a:Gval_d N (p.j.map P') (p.j.map L') (p.j.map P') H (p.j.map a) (h.map (e0.map (s.j.map a))):=
    pin a ▸ (gv _ _).mp (e0g (s.j.map a))
  obtain ⟨hinv,hinvo,hleft⟩:=zhu_residual_full_inverse h ho
  let tn:=hinv.composed ts
  have ontoN:Function.Surjective tn.map:=tsonto.comp hinvo
  have rvN:Qval_d N (p.j.map P') (p.j.map L') (p.j.map P') H (f.map σ) (h.map R0):=(val σ R0).mp rv
  have rsN:tn.map (h.map R0)=Rstar:=(congrArg ts.map (hleft R0)).trans tsR
  let ON:=image_cond_order_l (ZF.modelsKP ZS) ZN.1 f.map f.inj f.full OS
  have ON':Cond_order_d N (p.j.map P') (p.j.map L') (p.j.map P'):=by simpa only [pin] using ON
  obtain ⟨bN,bNg⟩:=gn.inhabited
  obtain ⟨eN',ckN,eNf,eNi⟩:=check_map_l ON' ZN gn bNg
  let eN:FullMap N EN:=⟨eN',eNi,eNf⟩
  have eNg a:Gval_d N (p.j.map P') (p.j.map L') (p.j.map P') H a (eN.map a):=
    (gval_check_map_l ON' ZN gn bNg eN' ckN a (eN' a)).mpr rfl
  have finalComm a:tn.map (eN.map (p.j.map a))=u.map a:=by
    have eq:=Gval_d.unique_l ON' ZN gn (eNg (p.j.map a)) (hpin a)
    exact (congrArg tn.map eq).trans ((congrArg ts.map (hleft _)).trans ((allS (s.j.map a)).trans (comm a)))
  exact ⟨⟨f.map σ,rpN,H,gn,eN,eNg,h.map R0,rvN,tn,ontoN,finalComm,rsN⟩⟩
#print axioms zhu_born_native_tail_factor
end UltimateL.RouteCol
