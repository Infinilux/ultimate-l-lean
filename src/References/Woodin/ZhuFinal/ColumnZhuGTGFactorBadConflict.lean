import ColumnZhuGTGBadConflict
import ColumnZhuGTGFactorFirst
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- The actual bad filter sign and the same common H factor cannot
coexist with the genuine original window agreement and literal R*.
The queried x need only belong to the evaluated model, not to the
original captured X or to any checked ground real. -/
theorem zhu_gtg_factor_bad_conflict {w η C A D η0 P R L H m HF Dpoint x Q T G:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (rank:V_d I m D)(above:M.mem w m)
    (high:ZhuHighRankPair CM S D)(B:ZhuCommonHighBackground CM high.old w η0 P R L H)
    {dn:Nonempty {x // M.mem x D}}{DZ:(rt_model_l D dn).Models ZF}
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)
    (cmp:ZhuGTGCapturedComparison CM S high B orig)
    (hf:V_d I w HF)(hfX:M.mem HF S.X)
    (xe:M.mem x S.E)(xf:Fn0_d w w x)
    (Rold:(rt_model_l D dn).Domain)
    (rrow:Rd_entry_d Rold.val (B.B.e B.value) S.FU)
    (agreement:∀u:(rt_model_l D dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l D dn).Domain) (⟨w,orig.wo⟩:(rt_model_l D dn).Domain) u→
      (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔
        Formula.satisfies (⟨fun k=>[Rold,orig.s 0,u].get k,fun _=>orig.s 0⟩:Env (rt_model_l D dn) 3) zhuStableInnerFormula))
    (original:∀u:(rt_model_l D dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l D dn).Domain) (⟨w,orig.wo⟩:(rt_model_l D dn).Domain) u→
      (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔M.mem u.val Dpoint))
    (rr:∀y,M.mem y (B.B.e B.value)↔M.mem y high.moved∧Fn0_d w w y)
    (Cbad:ZhuLowBackground CM high.old Q T G)
    (fac:ZhuGTGFactor CM B.B Cbad B.wD B.aD)
    (jb:(ZhuBgModel CM Cbad).Domain→(ZhuBgExt CM Cbad).Domain)
    (jg:∀v,Gval_d (ZhuBgModel CM Cbad) ⟨Q,Cbad.qD⟩ ⟨T,Cbad.rD⟩ ⟨Q,Cbad.qD⟩ (fun p=>M.mem p.val G) v (jb v))
    (y:(ZhuBgExt CM Cbad).Domain)(aH:(ZhuBgModel CM Cbad).Domain)
    (yx:Cbad.e y=x)(arow:Rd_entry_d (orig.s 8).val aH.val S.F0)
    (wrong:¬(ZhuStableContinuationQuery (preserves_zf_l Cbad.order (ZhuBgZF CM Cbad) (zhuBgGen CM Cbad))
       (jb ⟨w,high.oldw⟩) (jb aH) y↔M.mem x Dpoint)):
    False:=by
  have rel:ZhuNatRelation w x:=by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩:=xf.1 p px
    exact ⟨i,iw,j,jw,pair⟩
  obtain ⟨_,xm,_⟩:=high.moved_real_pin CM S hw rank above hf hfX xe rel
  obtain ⟨u,_,ux⟩:=(B.B.full B.value x).mp ((rr x).mpr ⟨xm,xf⟩)
  have aeq:aH=cmp.oldOuter:=Subtype.ext
    (S.F0iso.function.2.2 _ (S.F0iso.function.bound_l arow).1 _ (S.F0iso.function.bound_l arow).2 _
      (S.F0iso.function.bound_l cmp.oldOuterRead).2 arow cmp.oldOuterRead)
  have jeq v:jb v=fac.j.map v:=
    (jg v).unique_l Cbad.order (ZhuBgZF CM Cbad) (zhuBgGen CM Cbad) (fac.ground v)
  let NZ:=ZhuBgZF CM B.B
  let E0Z:=preserves_zf_l B.B.order NZ (zhuBgGen CM B.B)
  let E1Z:=preserves_zf_l Cbad.order (ZhuBgZF CM Cbad) (zhuBgGen CM Cbad)
  let i:FullMap (ZhuBgExt CM B.B) M:=⟨B.B.e,B.B.inj,B.B.full⟩
  let j:FullMap (ZhuBgExt CM Cbad) M:=⟨Cbad.e,Cbad.inj,Cbad.full⟩
  have ur:Fn0_d (cmp.e.map ⟨w,B.wD⟩) (cmp.e.map ⟨w,B.wD⟩) u:=
    (image_fn0_weak_iff_l (ZF.modelsKP E0Z) Z.1 i.map i.inj i.full).mpr
      (by simpa only [i,B.B.checks _ _ (cmp.ground ⟨w,B.wD⟩),ux] using xf)
  have yr:Fn0_d (fac.j.map ⟨w,B.wD⟩) (fac.j.map ⟨w,B.wD⟩) y:=
    (image_fn0_weak_iff_l (ZF.modelsKP E1Z) Z.1 j.map j.inj j.full).mpr
      (by simpa only [j,Cbad.checks _ _ (fac.ground ⟨w,B.wD⟩),yx] using xf)
  obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP NZ)
  have eq:=zhu_gtg_factor_truth CM B.B Cbad B.wD B.aD B.lD o.property cmp.oldOuter.property cmp.oldDeck.property
    B.omega empty B.heights B.product cmp.e cmp.ground B.σ B.name B.value B.evaluated cmp.oldPair fac u y ur yr (ux.trans yx.symm)
  have no:¬(Formula.satisfies (⟨fun k=>[B.value,cmp.e.map cmp.oldDeck,u].get k,fun _=>B.value⟩:
        Env (ZhuBgExt CM B.B) 3) zhuStableInnerFormula↔M.mem x Dpoint):=by
    intro h
    rw [jeq ⟨w,high.oldw⟩,jeq aH,aeq] at wrong
    exact wrong (eq.trans h)
  apply zhu_gtg_bad_conflict CM S hw rank above high B orig cmp hf hfX xe xf Rold rrow agreement original ux
  dsimp only
  by_cases hx:M.mem x Dpoint
  · exact .inr ⟨fun h=>no ⟨fun _=>hx,fun _=>h⟩,hx⟩
  · exact .inl ⟨Classical.byContradiction (fun nh=>no ⟨fun h=>(nh h).elim,fun h=>(hx h).elim⟩),hx⟩

#print axioms zhu_gtg_factor_bad_conflict
end UltimateL.RouteCol
