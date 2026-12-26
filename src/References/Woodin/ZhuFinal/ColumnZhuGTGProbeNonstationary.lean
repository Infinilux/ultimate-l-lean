import ColumnZhuGTGActualBadCase
import ColumnZhuGTGBadCapture
import ColumnZhuBadGenericGlobal
import UBDerivedBadCommonActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000

/-- Actual nonstationarity at the original fixed query and one
concrete ordinal probe. The selected tail starts strictly above
the full source window, so its first block absorbs the same bad
generic. All marked packet fields are literally retained. -/
theorem zhu_gtg_probe_nonstationary {w Rold Dpoint lam α χ δ Vχ Vδ Vm a η L o n δ0 V0 m HF P R P1 R1 b1 P_low:M.Domain}
    (s:ZhuSmallProbeDraft CM w Dpoint lam α χ Vχ Vδ Vm a)
    (hw:M.IsOmega w)(χδ:M.mem χ δ)(wχ:M.mem w χ)
    (regχ:M.IsRegularCardinal I χ)(strχ:M.IsStrongLimitCardinal I χ)(topOriginal:ZhuPosetTop s.p.val s.q.val s.σ.val)
    (rχ:V_d I χ Vχ)(rδ:V_d I δ Vδ)
    (fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (empty:∀x,¬M.mem x o)(ow:M.mem o w)(nw:M.mem n w)(succ:M.SuccessorOf n o)
    (e0:Rd_entry_d o δ0 η)(r0:V_d I δ0 V0)(lt:M.mem δ δ0)(od0:Woodin_d I δ0)
    (rm:V_d I m Vm)(above:M.mem w m)(reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (allbelow:∀i δ,Rd_entry_d i δ η→M.mem δ m)
    (av:M.mem η Vm)(pv:M.mem P Vm)(rv:M.mem R Vm)(lv:M.mem L Vm)
    (hf:V_d I w HF)(prod:Fp_product_d Z w η P R)(stage:Fp_stage_d Z w η n P1 R1 b1)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)(outer:(orig.s 8).val=a)
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (orig.a i).val P_low)
    (agreement:Formula.satisfies (⟨fun i=>[⟨w,orig.wo⟩,orig.s 8,orig.s 0,⟨Rold,rd⟩].get i,
      fun _=>orig.s 0⟩:Env (rt_model_l Vm dn) 4) zhuWindowAgreementFormula)
    (original:∀u:(rt_model_l Vm dn).Domain,Fn0_d (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) (⟨w,orig.wo⟩:(rt_model_l Vm dn).Domain) u→
      (ZhuStableContinuationQuery DZ ⟨w,orig.wo⟩ (orig.s 8) u↔M.mem u.val Dpoint))
    (cnt:∃f:Nat→M.Domain,Function.Surjective f):
    ¬Cs_stationary_d I w s.X s.S s.C:=by
  intro stat
  let extra:List M.Domain:=[P_low,Rold,P1,R1,b1]++List.ofFn (fun i:Fin 18=>(orig.a i).val)++List.ofFn (fun i:Fin 9=>(orig.s i).val)
  obtain ⟨C,A,S,high,mx,t,B0,F,w',k,V',Q',T',σ',a',e,V,G,x,tc,ti,GU,xU,brow,fr,bs,we,ke,ve,qe,te,se,ae,bad,gE,xE,ct,bt,gs⟩:=
    zhu_gtg_bad_capture CM s hw fn woodin inc empty e0 rδ r0 lt od0 rm above reg str hf stat extra (P:=P) (R:=R)
  have mark v (hv:v∈extra):M.mem v S.X:=mx _ (List.mem_append.mpr (.inr hv))
  have ax i:M.mem (orig.a i).val S.X:=mark _
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))))
  have sx i:M.mem (orig.s i).val S.X:=mark _ (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have lowX:=mark P_low (by simp [extra])
  have RX:=mark Rold (by simp [extra])
  have P1X:=mark P1 (by simp [extra])
  have R1X:=mark R1 (by simp [extra])
  have b1X:=mark b1 (by simp [extra])
  have hfX:M.mem HF S.X:=mx HF (by simp [zhuGTGBadPins])
  have jX:M.mem s.j S.X:=mx s.j (by simp [zhuGTGBadPins])
  have ηX:M.mem η S.X:=mx η (by simp [zhuGTGBadPins])
  have PX:M.mem P S.X:=mx P (by simp [zhuGTGBadPins])
  have R_X:M.mem R S.X:=mx R (by simp [zhuGTGBadPins])
  have LX:M.mem L S.X:=mx L (by simp [zhuGTGBadPins])
  obtain ⟨η0,_,ηe⟩:=S.F0iso.function.2.1 η ηX
  obtain ⟨P0,_,pe⟩:=S.F0iso.function.2.1 P PX
  obtain ⟨R0,_,re⟩:=S.F0iso.function.2.1 R R_X
  obtain ⟨L0,_,le⟩:=S.F0iso.function.2.1 L LX
  obtain ⟨P10,_,p1e⟩:=S.F0iso.function.2.1 P1 P1X
  obtain ⟨R10,_,r1e⟩:=S.F0iso.function.2.1 R1 R1X
  have wl:Rd_entry_d w w S.F0:=by
    simpa only [orig.wEq] using (zhu_gtg_counted_pin CM S hw lowtr lowct lowX (low 0 (.inl (by decide)))).1
  have we0:Rd_entry_d w w' S.F0:=((fr _ _).mp we).2
  have weq:w'=w:=S.F0iso.function.2.2 _ (S.F0iso.function.bound_l we0).1 _ (S.F0iso.function.bound_l we0).2 _
    (S.F0iso.function.bound_l wl).2 we0 wl
  subst w'
  have ve0:=((fr _ _).mp ve).2
  have qe0:=((fr _ _).mp qe).2
  have te0:=((fr _ _).mp te).2
  have se0:=((fr _ _).mp se).2
  have ae0:=((fr _ _).mp ae).2
  have bad' := bad
  obtain ⟨_,_,_,_,_,_,_,_,ord,b,p,τ,_,_,_,genB,_,_,_,_,_⟩:=bad'
  have gen:=zhu_bad_generic_global CM S hw rχ s.pV s.vX brow ve0 qe0 bt genB
  have gD:=high.bad_filter_inside CM S rm reg.isCardinal above bt ct bs gE gs
  have gsub:M.MemberSubset G Q':=fun p hp=>(gen.proper p hp).1
  obtain ⟨_,_,_,_,reg0,_,_,_⟩:=od0
  have χ0:=reg0.isCardinal.1.transitive δ lt χ χδ
  obtain ⟨Hdata,Hinit,H,B,⟨first⟩,rs,bai,rr⟩:=zhu_bad_common_actual CM S hw fn woodin inc rm above reg str high allbelow
    hf hfX ord gen gD gsub rχ wχ regχ strχ χ0 s.pV s.qV topOriginal qe0 te0 se0 empty ow nw succ e0 ηX av pv rv lv
    ηe pe re le prod stage p1e r1e b1X
  exact zhu_gtg_actual_bad_case CM S hw rm above high B orig outer ax sx lowtr lowct lowX low ηe rs bai rr hf hfX xE
    real rd RX agreement original rχ wχ s Hdata first jX brow ve0 qe0 te0 se0 ae0 bad cnt

#print axioms zhu_gtg_probe_nonstationary
end UltimateL.RouteCol
