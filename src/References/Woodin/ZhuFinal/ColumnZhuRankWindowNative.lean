import ColumnZhuRankWindowAdequacy
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- Direct native receiver of the generalized rank adequacy theorem.
This produces the ORIGINAL β0/whole-X stable minimum in the actual
inaccessible rank, not a relative truth proposition left unparsed. -/
theorem zhu_rank_window_native {w m D c R:M.Domain}(hw:M.IsOmega w)(wm:M.mem w m)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(s:Smem_d I c D R)
    (NC:(smdl_structure_l I (R:=R) s.1.2.1).Models ZFC)
    (d:ZhuGTGGroundDeck (smdl_structure_l I (R:=R) s.1.2.1) (ZFC.models_zf_l NC))
    {NP idx o:(smdl_structure_l I (R:=R) s.1.2.1).Domain}
    (cl:ZhuGTGCertLaw (ZFC.models_zf_l NC) d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw (ZFC.models_zf_l NC) d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p)
    {β X:M.Domain}(βm:M.mem β D)
    (least:ZhuDeckLeast zhuCertTraceFormula
      (d.stable.image (ZFC.models_zf_l NC) Z (zhu_rank_include CM rank s)) β X):
    ∃a B,(zhu_rank_include CM rank s).map a=β∧(zhu_rank_include CM rank s).map B=X∧
      ZhuDeckLeast zhuCertTraceFormula d.stable a B:=by
  let N:=smdl_structure_l I (R:=R) s.1.2.1
  let NZ:=ZFC.models_zf_l NC
  let j:=zhu_rank_include CM rank s
  let ds:=d.stable
  let b: N.Domain:=⟨β,βm⟩
  have Xm:M.mem X D:=v_subset_mem_l I rank d.tr.R.property least.1.2.1.1
  let B:N.Domain:=⟨X,Xm⟩
  let v:Fin 30→N.Domain:=fun i=>[d.w,d.tr.H,d.tr.h,d.b,NP,idx,o,d.cert.NP,d.cert.one,
    d.cert.C,d.cert.F,d.cert.T,d.cert.cr,d.cert.cd,d.p,d.x,d.f,d.g,d.U,d.z,d.cert.lam,
    d.cert.P,d.cert.Q,d.tr.R,d.P,d.L,d.τ,d.tr.packet,b,B].get i
  let ρ:Env M 32:=⟨fun i=>if h:i.val<30 then (v ⟨i.val,h⟩).val else
    if i.val=30 then m else D,fun _=>D⟩
  have slot (i:Fin 30):ρ.bound ⟨i.val,by omega⟩=(v i).val:=by
    change (if h:i.val<30 then (v ⟨i.val,h⟩).val else if i.val=30 then m else D)=(v i).val
    rw [dite_eq_left i.isLt]
  have pins (i:Fin 30):M.mem (ρ.bound ⟨i.val,by omega⟩) (ρ.bound 31):=by
    change M.mem (ρ.bound ⟨i.val,by omega⟩) D
    rw [slot];exact (v i).property
  have omegaEq:d.w.val=w:=by
    have h:=image_omega_kp_l j.map j.inj j.full NZ (ZF.modelsKP Z) d.cert.hw
    exact h.eq_l Z.1 hw
  have wh:ρ.bound 0=w:=omegaEq
  have mEq:ρ.bound 30=m:=rfl
  have dEq:ρ.bound 31=D:=rfl
  let u (i:Fin 30):N.Domain:=⟨ρ.bound ⟨i.val,by omega⟩,pins i⟩
  have us (i:Fin 30):u i=v i:=Subtype.ext (slot i)
  have lowerRead {n:Nat}(φ:Formula 1 n)(closed:φ.FreeClosed)(a:Fin n→Fin 30):
      Formula.satisfies ρ (lr_rel_m φ (.bound 31) (zhuWinTerm ∘ a))↔
        Formula.satisfies (⟨fun i=>v (a i),fun _=>v 0⟩:Env N n) φ:=by
    refine (zhu_win_relative_read Z ρ s (v_transitive_l I rank) pins φ closed a).trans ?_
    exact Formula.closed_env_l _ closed (funext fun i=>us (a i))
  have hc:Formula.satisfies ρ zhuWinCert:=(lowerRead _ zhuGTGCertFormula_closed zhuWinCertSlots).mpr
    ((zhuGTGCertFormula_read NZ _).mpr cl)
  have ht:Formula.satisfies ρ zhuWinTrace:=(lowerRead _ zhuGTGTraceFormula_closed zhuWinTraceSlots).mpr
    ((zhuGTGTraceFormula_read NZ _).mpr tl)
  have hp:Formula.satisfies ρ zhuWinPack:=by
    exact (rt_tuple0_sat_l Z.1 ρ (zhuWinTerm ∘ zhuWinPackSlots) (.bound 27)).mpr (zhu_trace_tuple_image j d.tr.pack)
  have hl:Formula.satisfies ρ zhuWinUpperLeast:=
    (Formula.satisfies_bind ρ _ _).mpr ((zhuStableLeastFormula_read Z _ zhuCertTraceFormula_closed _).mpr least)
  have out:=zhu_rank_window_adequacy CM ρ (wh.symm ▸ hw) (wh.symm ▸ mEq.symm ▸ wm)
    (mEq.symm ▸ reg) (mEq.symm ▸ str) (dEq.symm ▸ mEq.symm ▸ rank) pins hc ht hp hl
  have lt:Formula.satisfies (⟨fun i=>v (zhuWinLeastSlots i),fun _=>v 0⟩:Env N 12)
      (zhuStableLeastFormula zhuCertTraceFormula):=
    (lowerRead _ (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed) zhuWinLeastSlots).mp out
  exact ⟨b,B,rfl,rfl,(zhuStableLeastFormula_read NZ _ zhuCertTraceFormula_closed _).mp lt⟩
#print axioms zhu_rank_window_native
end UltimateL.RouteCol
