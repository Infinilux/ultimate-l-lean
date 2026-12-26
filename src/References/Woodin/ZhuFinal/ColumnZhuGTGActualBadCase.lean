import ColumnZhuGTGFactorBadConflict
import ColumnZhuCapturedBadNativeSign
import ColumnZhuWindowBairePin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- The genuinely captured bad witness, with its native source
elementary map, is incompatible with the actual symmetric
common-H factor at the original fixed query. All signs are derived
from the original native name/forcing relation. -/
theorem zhu_gtg_actual_bad_case {w η C A Vm η0 P0 R0 L0 H m HF Dpoint x Q T G lam α χ Vχ Vδ a P_low Rold:M.Domain}
    {Φ:List Lr_formula}(S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (rank:V_d I m Vm)(above:M.mem w m)
    (high:ZhuHighRankPair CM S Vm)(B:ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)
    (outer:(orig.s 8).val=a)
    (ax:∀i,M.mem (orig.a i).val S.X)(sx:∀i,M.mem (orig.s i).val S.X)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)(lowX:M.mem P_low S.X)
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (orig.a i).val P_low)
    (aedge:Rd_entry_d η η0 S.F0)
    (rs:M.mem (B.B.e B.value) high.moved)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨B.B.e B.value,rs⟩)
    (rr:∀y,M.mem y (B.B.e B.value)↔M.mem y high.moved∧Fn0_d w w y)
    (hf:V_d I w HF)(hfX:M.mem HF S.X)
    (xe:M.mem x S.E)
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)(RX:M.mem Rold S.X)
    (agreement:Formula.satisfies (⟨fun i=>[⟨w,orig.wo⟩,orig.s 8,orig.s 0,⟨Rold,rd⟩].get i,
      fun _=>orig.s 0⟩:Env (rt_model_l Vm dn) 4) zhuWindowAgreementFormula)
    (original:∀u:(rt_model_l Vm dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) u→
      (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔M.mem u.val Dpoint))
    (rχ:V_d I χ Vχ)(wχ:M.mem w χ)
    (s:ZhuSmallProbeDraft CM w Dpoint lam α χ Vχ Vδ Vm a)
    (Hdata:ZhuBGValues CM high.old Q T G)
    (first:ZhuGTGFirstData CM (H:=H) Hdata.base B.wD B.aD)
    {B0 V0 σ a0 bcode Lb:M.Domain}
    (jX:M.mem s.j S.X)
    (brow:Rd_entry_d s.X B0 S.F0)(ve:Rd_entry_d Vχ V0 S.F0)
    (qe:Rd_entry_d s.p.val Q S.F0)(te:Rd_entry_d s.q.val T S.F0)
    (se:Rd_entry_d s.σ.val σ S.F0)(ae:Rd_entry_d s.a0 a0 S.F0)
    (bad:ZhuBadMarkedWitness Z zhuStableContinuationFormula zhuStableContinuationFormula_closed
      B0 bcode Lb w Q T σ a0 Dpoint G x)
    (cnt:∃f:Nat→M.Domain,Function.Surjective f):False:=by
  have dt:=v_transitive_l I rank
  have ⟨wl,wm⟩:=zhu_gtg_counted_pin CM S hw lowtr lowct lowX (low 0 (.inl (by decide)))
  rw [orig.wEq] at wl wm
  obtain ⟨cmp⟩:=zhu_gtg_captured_comparison CM S hw dt high B orig ax sx lowtr lowct lowX low aedge rs br cnt
  have rrow:=zhu_window_baire_row CM S hw high dt orig.wo rd DZ real RX wm rs br
  obtain ⟨fac⟩:=zhu_gtg_factor_first CM B.B Hdata.base B.wD B.aD B.lD B.omega B.heights B.product first
  obtain ⟨jb,y,aH,jg,yx,arow,wrong⟩:=zhu_captured_bad_native_sign CM S hw rχ wχ s high dt Hdata jX brow ve wl qe te se ae bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xf,_,_,_⟩:=
    zhu_bad_marked_witness_read Z zhuStableContinuationFormula_closed hw bad
  exact zhu_gtg_factor_bad_conflict CM S hw rank above high B orig cmp hf hfX xe xf ⟨Rold,rd⟩ rrow
    ((zhu_window_agreement_read DZ _).mp agreement) original rr Hdata.base fac jb jg y aH yx (outer.symm ▸ arow) wrong

#print axioms zhu_gtg_actual_bad_case
end UltimateL.RouteCol
