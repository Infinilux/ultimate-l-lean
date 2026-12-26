import ColumnZhuFixedOuterPreparation
import ColumnZhuStandardSourceBirth
import ColumnZhuGTGGroundLowMarker
import ColumnZhuInverseCofinalInacc
import ColumnZhuGlobalPairChosenRankPins
import ColumnZhuBornLambdaHom
import UBDerivedTailSameStandard
import UBDerivedBornPairHomWitness
import ColumnZhuActualSourceInnerBit
import ColumnZhuFinalSignedBirth
import UBDerivedBornStandardResidual
import ColumnZhuStandardStageCardinals
import ColumnZhuStandardStageWoodins
import ColumnZhuStandardGlobalSigns
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Prelim UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000

/-- The actual fixed forward source, in the precise augmented inverse
callback signature.  The literal stable source value in the original
full symmetric collapse is the witness returned. -/
theorem zhu_prepared_outer_forward {w R θ z x f g E₀:M.Domain}
    (prep:ZhuFixedOuterPreparation Z w R θ z)(adplus:PrincipalADPlus Z R)
    (es:M.MemberSubset E₀ R):
    VpAugmentedFixedOuterForward w R prep.code.U x f g E₀:=by
  classical
  obtain ⟨w',θ',real',th',ad,dc',inf,det⟩:=adplus
  have we:w'=w:=real'.1.eq_l Z.1 prep.eff.real.1
  have dc:Dc_d J w:=we ▸ dc'
  intro W X CW ZX ZW JW w0 lam Kp P L F j hw card cof countW larg η Vη heights increasing sup woodRow low gen Y ZY u ug r rg i io code S T codeeq ocode omega seed exact bounded xr fr gr eSub goal
  let KW:=ZF.modelsKP ZW
  let CY:=preserves_zfc_l (Levy.poset ZW low) CW gen
  let KY:=ZF.modelsKP ZY
  obtain ⟨enumW,ontoW⟩:=countW
  have count0:∃d:Nat→W.Domain,Function.Surjective d:=⟨enumW,ontoW⟩
  have countY:=extension_countable_l (B:=P) (R:=L) (z:=P) (G:=fun p=>X.mem (j.map p) F) ZW enumW ontoW
  obtain ⟨d,v,source,read,first,vx,vf,vg,vu,vz,vl,vp,vq,vQ,vV,vτ,p0,ob,bs,win⟩:=
    zhu_gtg_initial_source_read Z CY i io countY prep.eff prep.data prep.code ad dc inf
      prep.ow prep.qr prep.top prep.alltop prep.name es goal
  obtain ⟨u0,u0g,all0⟩:=zhu_actual_checked_map ZW (Levy.poset ZW low) gen
  have uall:∀a,Y.IsOrdinal a→∃b,W.IsOrdinal b∧u.map b=a:=by
    intro a oa
    obtain ⟨b,bo,be⟩:=all0 a oa
    exact ⟨b,bo,((ug b).unique_l (Levy.poset ZW low) ZW gen (u0g b)).trans be⟩
  obtain ⟨pin,pfields,pz,pl,pP,pQ⟩:=zhu_gtg_initial_ground_pins Z ZW ZY i u io uall omega codeeq prep.eff prep.ow d
  have pfirst (k:Fin 14):u.map (pin.fields ZW k)=v ⟨k.val,by omega⟩:=(pfields k).trans (first k).symm
  obtain ⟨s,a,deck,source0,β0,root,arows,dp,de,be,bo,sp,srow,lowrows,rootrow,cert,pins⟩:=
    zhu_gtg_standard_source_birth CW ZX j u hw card.1.1 low gen ug r rg bounded (η:=η) pin v read
      pfirst (codeeq.trans vu.symm) (pz.trans vz.symm) (pl.trans vl.symm) (pP.trans vp.symm) (pQ.trans vq.symm)
      (vx.symm ▸ xr) (vf.symm ▸ fr) (vg.symm ▸ gr) ob xr
  let W' := s.model
  let C' := s.zfc
  let Z' := ZFC.models_zf_l C'
  let K' := ZF.modelsKP Z'
  let J' := kp_pair_l K'
  let w' := s.j.map w0
  let lam' := s.j.map lam
  let s7:Fin 7→W'.Domain:=fun k=>[deck,s.j.map code,s.j.map pin.z,s.j.map pin.cert.lam,
    s.j.map pin.cert.P,s.j.map pin.cert.Q,β0].get k
  let s9:Fin 9→W'.Domain:=fun k=>[deck,s.j.map code,s.j.map pin.z,s.j.map pin.cert.lam,
    s.j.map pin.cert.P,s.j.map pin.cert.Q,β0,source0,deck].get k
  have wa:a 0=w':=lowrows 0
  have hw':W'.IsOmega w':=image_omega_kp_l s.j.map s.j.inj s.j.full ZW K' hw
  have ar15:s.i.map (a 15)=v 15:=arows 15
  have ar16:s.i.map (a 16)=v 16:=arows 16
  have ar17:s.i.map (a 17)=v 17:=arows 17
  obtain ⟨_,_,_,_,_,_,_,P_low,lowtr,lowct,lowmark⟩:=zhu_gtg_ground_low_marker Z' ZY s.i (wa.symm ▸ hw') dp sp
    (srow.symm ▸ read) (ar15.symm ▸ vx.symm ▸ xr) (ar16.symm ▸ vf.symm ▸ fr) (ar17.symm ▸ vg.symm ▸ gr)
  have larg':∀α,W'.IsOrdinal α→∃m,W'.mem α m∧W'.IsRegularCardinal J' m∧W'.IsStrongLimitCardinal J' m:=
    zhu_inverse_cofinal_inacc CW hw (Levy.poset ZW s.low) s.gen s.j s.ground larg C' (FullMap.identity W') (fun α _=>⟨α,rfl⟩)
  obtain ⟨Rold,realOld⟩:=baire_exists_l J' Z' hw'
  obtain ⟨HF,hf⟩:=ZF.v_exists_l J' Z' (hw'.isOrdinal K')
  have low0:∀i:Fin 18,i.val<9∨14≤i.val→W'.mem (a i) P_low:=lowmark
  have base:EffQLowBase (s.j.map pin.z) (a 1) (a 2):=eff_Q_low_of_pins pins
  have ze':∀x,¬W'.mem x (s.j.map pin.z):=fun x hx=>by
    obtain ⟨b,bz,_⟩:=(s.j.full pin.z x).mp hx
    exact pin.ze b bz
  have count':∃l:Nat→W'.Domain,Function.Surjective l:=
    extension_countable_l (B:=s.P₀) (R:=s.R₀) (z:=s.P₀) (G:=fun p=>W.mem p s.P₀∧X.mem (j.map p) F) ZW enumW ontoW
  have sp0:Rt_tuple_d (fun i:Fin 7=>s9 ⟨i.val,by omega⟩) (s9 7):=sp
  have sourceActual:Formula.satisfies (⟨fun k=>[i.map R,s.i.map source0].get k,fun _=>i.map R⟩:Env Y 2) zhuGTGSourceInner:=
    (zhuGTGSourceInner_read ZY _).mpr ⟨v,srow.symm ▸ read⟩
  have subX:X.MemberSubset (r.map (v 29)) (r.map (i.map R)):=
    (image_subset_iff_l r.map r.inj r.full).mpr bs
  have wv:v 0=u.map w0:=(pfirst 0).symm
  have rw0:r.map (u.map w0)=j.map w0:=rg w0 _ (ug w0)
  have typedX:∀x,X.mem x (r.map (i.map R))→Fn0_d (j.map w0) (j.map w0) x:=by
    intro x xx
    obtain ⟨y,yr,rfl⟩:=(r.full (i.map R) x).mp xx
    have rf:Fn0_d (u.map w0) (u.map w0) y:=wv ▸ read.2.2.2.2.2.2.2.2.2.1 y yr
    exact rw0 ▸ image_fn0_weak_l KY ZX.1 r.map r.inj r.full rf
  have sourceBit:=zhu_actual_source_inner_bit CY countY read
  have sourceR:Y.mem (s.i.map root) (i.map R):=rootrow.symm ▸ xr
  obtain ⟨j0,j0g,jall0⟩:=zhu_actual_checked_map ZW (Levy.poset ZW s.low) s.gen
  have jall:∀a,W'.IsOrdinal a→∃b,s.j.map b=a:=by
    intro a oa
    obtain ⟨b,_,eq⟩:=jall0 a oa
    exact ⟨b,((s.ground b).unique_l (Levy.poset ZW s.low) ZW s.gen (j0g b)).trans eq⟩
  have cofC:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w0 κ∧
      W.IsRegularCardinal JW κ∧W.IsStrongLimitCardinal JW κ:=by
    intro α αl
    obtain ⟨δ,δl,αδ,wd⟩:=cof α αl
    obtain ⟨w2,_,hw2,wδ,reg,str,_,_⟩:=wd
    exact ⟨δ,δl,αδ,(hw2.eq_l ZW.1 hw) ▸ wδ,reg,str⟩
  obtain ⟨inf1,cut⟩:=zhu_standard_stage_cofinal_cardinals CW s hw card cofC
  obtain ⟨κ,aCut,κl,acl,_,aκ,_,big,scut,cutl⟩:=cut s.α s.lt
  obtain ⟨η1,Vη1,af1,inc1,sup1,wood1⟩:=zhu_standard_stage_woodin_tail CW s hw card.1.1 heights increasing sup woodRow
  obtain ⟨K1,P1,L1,lv,F1,k0,comm,g1,t1,onto1,tg,bounded1⟩:=
    zhu_born_standard_residual CW ZX j u hw card.1.1 low gen ug r rg s bounded big (s.j.mem.mpr aκ) scut cutl
  let j1:=k0.composed r
  let r1:=t1.composed r
  let Y1:=extension_l W' Z' P1 L1 P1 (fun p=>X.mem (j1.map p) F1)
  let ZY1:=preserves_zf_l (Levy.poset Z' lv) Z' g1
  have r1g:∀c y,Gval_d W' P1 L1 P1 (fun p=>X.mem (j1.map p) F1) c y→r1.map y=j1.map c:=by
    intro c y hy
    exact congrArg r.map (tg c y hy)
  obtain ⟨R1,R1e⟩:=onto1 (i.map R)
  have bounded1':∀x,X.mem x (r1.map R1)↔VpNativeBoundedReal Z' j1 w' lam' F1 x:=by
    change ∀x,X.mem x (r.map (t1.map R1))↔_
    rw [R1e]
    exact bounded1
  obtain ⟨u1,u1g,_⟩:=zhu_actual_checked_map Z' (Levy.poset Z' lv) g1
  have sameChecks:∀c,(u1.composed t1).map (s.j.map c)=s.i.map (s.j.map c):=by
    intro c
    exact (tg _ _ (u1g (s.j.map c))).trans ((comm c).trans (s.square c).symm)
  obtain ⟨_,deq,seq,_,_⟩:=zhu_born_checked_agreement ZW Z' ZY s.j s.i (u1.composed t1)
    (fun c=>(sameChecks c).symm) jall pin a dp sp lowrows v read arows
      (vx.symm ▸ xr) (vf.symm ▸ fr) (vg.symm ▸ gr) sourceR bo
  have sourceTruth:Formula.satisfies (⟨fun k=>[R1,u1.map source0].get k,fun _=>R1⟩:Env Y1 2) zhuGTGSourceInner:=
    (zhu_gtg_source_inner_iso t1 onto1 R1e seq.symm).mpr sourceActual
  obtain ⟨m,Vm,wm,lm,regm,strm,rankm,rd,adW,sdW,dn,DZ,Dpoint,B1,Fw,Tplus,Tminus,dsub,global,comp,point,⟨Sdec,k,l,n,U0,B0,α0,βp,rows,rowD,lpins,aD,bD⟩,sourceTails⟩:=
    zhu_global_pair_chosen_rank_pins C' ZX hw' inf1 af1 inc1 sup1 wood1 j1 lv g1 r1 r1g bounded1'
      u1 u1g larg' count' a s9 wa dp sp0 cert ze' base low0 realOld hf lowtr (wa ▸ lowct) sourceTruth
  suffices signs:∀y:Y1.Domain,Y1.mem y R1→
      (Tp_projection_d (kp_pair_l (ZF.modelsKP ZY1)) (u1.map w') (u1.map w') (u1.map B1) (u1.map Fw) (u1.map Tplus) y↔
        Formula.satisfies (⟨fun i=>[R1,u1.map deck,y].get i,fun _=>R1⟩:Env Y1 3) zhuStableInnerFormula)∧
      (Tp_projection_d (kp_pair_l (ZF.modelsKP ZY1)) (u1.map w') (u1.map w') (u1.map B1) (u1.map Fw) (u1.map Tminus) y↔
        ¬Formula.satisfies (⟨fun i=>[R1,u1.map deck,y].get i,fun _=>R1⟩:Env Y1 3) zhuStableInnerFormula) by
    have signs':∀y:Y1.Domain,Y1.mem y R1→
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZY1)) (u1.map w') (u1.map w') (u1.map B1) (u1.map Fw) (u1.map Tplus) y↔
          Y.mem (t1.map y) (v 29))∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZY1)) (u1.map w') (u1.map w') (u1.map B1) (u1.map Fw) (u1.map Tminus) y↔
          ¬Y.mem (t1.map y) (v 29)):=by
      intro y yr
      obtain ⟨pos,neg⟩:=signs y yr
      have deckImage:t1.map (u1.map deck)=v 24:=deq.symm.trans de
      have bit:=(zhu_gtg_inner_bit_iso t1 onto1 R1e deckImage (x:=y) rfl).trans (sourceBit (t1.map y))
      exact ⟨pos.trans bit,neg.trans (not_congr bit)⟩
    have comm0:∀c,t1.map (u1.map (s.j.map c))=u.map c:=fun c=>(tg _ _ (u1g (s.j.map c))).trans (comm c)
    have hom:=zhu_born_hom_of_iso_signed CW ZX j u hw card.1.1 low gen ug r rg bs typedX bounded s ZY1 u1 t1 onto1 comm0
      R1e global.2.1 global.2.2.1 global.2.2.2.1 global.2.2.2.2.1 comp signs'
    exact ⟨v 29,bs,win,hom⟩
  exact zhu_standard_global_pair_signs C' ZX j1 u1 hw' inf1 af1 inc1 sup1 wood1 lv g1 u1g r1 r1g bounded1'
    global comp realOld rd wm lm regm strm rankm hf lowtr (wa ▸ lowct) count' a s9 adW sdW wa dp sp0 rows rowD ze' lpins aD bD
      sourceTails sourceTruth

#print axioms zhu_prepared_outer_forward
end UltimateL.RouteCol

