import ColumnZhuGTGCapturedComparison
import ColumnZhuWindowEvaluatedAgreement
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- Actual bad sign contradicts the universal genuine old-window
agreement proved by the fresh zero cases. This is the critical
outer versus CURRENT INNER repair: no assertion that the evaluated
model's own further collapse has its current reals is used. -/
theorem zhu_gtg_bad_conflict {w η C A D η0 P R L H m HF Dpoint x:M.Domain}{Φ:List Lr_formula}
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
    {u:(ZhuBgExt CM B.B).Domain}(ux:B.B.e u=x)
    (bad:
      let b:=Formula.satisfies (⟨fun k=>[B.value,cmp.e.map cmp.oldDeck,u].get k,fun _=>B.value⟩:
        Env (ZhuBgExt CM B.B) 3) zhuStableInnerFormula
      (b∧¬M.mem x Dpoint)∨(¬b∧M.mem x Dpoint)):
    False:=by
  let dt:=v_transitive_l I rank
  have rel:ZhuNatRelation w x:=by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩:=xf.1 p px
    exact ⟨i,iw,j,jw,pair⟩
  obtain ⟨xd,xm,xx⟩:=high.moved_real_pin CM S hw rank above hf hfX xe rel
  let y:(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain:=⟨x,xm⟩
  let v:(rt_model_l D dn).Domain:=⟨x,xd⟩
  let N:=rt_model_l D dn
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a u=>⟨fun h=>⟨⟨u,dt _ a.property _ h⟩,h,rfl⟩,by rintro ⟨u,h,rfl⟩;exact h⟩⟩
  have real:Fn0_d (⟨w,orig.wo⟩:N.Domain) (⟨w,orig.wo⟩:N.Domain) v:=
    (image_fn0_weak_iff_l (ZF.modelsKP DZ) Z.1 e.map e.inj e.full).mpr xf
  have exactOriginal:(Formula.satisfies (⟨fun k=>[Rold,orig.s 0,v].get k,fun _=>orig.s 0⟩:Env N 3)
    zhuStableInnerFormula↔M.mem x Dpoint):=(agreement v real).symm.trans (original v real)
  let ζ:Env (rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩) 3:=
    ⟨fun k=>[⟨B.B.e B.value,cmp.rs⟩,cmp.movedDeck,y].get k,fun _=>cmp.movedDeck⟩
  let ρ:Env N 3:=⟨fun k=>[Rold,orig.s 0,v].get k,fun _=>orig.s 0⟩
  have pins k:Rd_entry_d (ρ.bound k).val (ζ.bound k).val S.FU:=
    Fin.cases rrow (Fin.cases cmp.movedDeckRead (Fin.cases xx (fun k=>k.elim0))) k
  have moved:(Formula.satisfies ζ zhuStableInnerFormula↔M.mem x Dpoint):=
    (high.moved_query CM S hw dt zhuStableInnerFormula zhuStableInnerFormula_closed dn ρ ζ pins).symm.trans exactOriginal
  have old:Formula.satisfies (⟨fun k=>[B.value,cmp.e.map cmp.oldDeck,u].get k,fun _=>B.value⟩:
    Env (ZhuBgExt CM B.B) 3) zhuStableInnerFormula↔M.mem x Dpoint:=
    (cmp.sameSign u y ux).trans moved
  rcases bad with ⟨h,no⟩|⟨no,h⟩
  · exact no (old.mp h)
  · exact no (old.mpr h)

#print axioms zhu_gtg_bad_conflict
end UltimateL.RouteCol
