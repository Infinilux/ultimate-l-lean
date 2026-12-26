import ColumnZhuRankWindowFullRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(CN:N.Models ZFC)
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

/-- Exact stable minimum in an arbitrary native rank-window extension,
e.g. the actual V_m[H] name quotient, whose full map onto V_m^{W[H]}
has been proved. No definitional identification with the rank model is
assumed. -/
theorem zhu_rank_window_full_minimum (j:FullMap M N){m D:N.Domain}
    (reg:N.IsRegularCardinal I m)(str:N.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(range:∀a,N.mem a D↔∃x,j.map x=a)
    (d:ZhuGTGGroundDeck M Z)(above:N.mem (j.map d.w) m)
    {NP idx o:M.Domain}
    (cl:ZhuGTGCertLaw Z d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p)
    {β X:N.Domain}(βm:N.mem β D)
    (least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) β X):
    ∃a B,j.map a=β∧j.map B=X∧ZhuDeckLeast zhuCertTraceFormula d.stable a B:=by
  let ds:=d.stable
  obtain ⟨b,be⟩:=(range β).mp βm
  have Xm:N.mem X D:=v_subset_mem_l I rank ((range _).mpr ⟨d.tr.R,rfl⟩) least.1.2.1.1
  obtain ⟨B,Be⟩:=(range X).mp Xm
  let v:Fin 30→M.Domain:=fun i=>[d.w,d.tr.H,d.tr.h,d.b,NP,idx,o,d.cert.NP,d.cert.one,
    d.cert.C,d.cert.F,d.cert.T,d.cert.cr,d.cert.cd,d.p,d.x,d.f,d.g,d.U,d.z,d.cert.lam,
    d.cert.P,d.cert.Q,d.tr.R,d.P,d.L,d.τ,d.tr.packet,b,B].get i
  let ρ:Env N 32:=⟨fun i=>if h:i.val<30 then j.map (v ⟨i.val,h⟩) else
    if i.val=30 then m else D,fun _=>D⟩
  have slot (i:Fin 30):ρ.bound ⟨i.val,by omega⟩=j.map (v i):=by
    change (if h:i.val<30 then j.map (v ⟨i.val,h⟩) else if i.val=30 then m else D)=j.map (v i)
    rw [dite_eq_left i.isLt]
  have pins (i:Fin 30):N.mem (ρ.bound ⟨i.val,by omega⟩) (ρ.bound 31):=by
    change N.mem (ρ.bound ⟨i.val,by omega⟩) D
    rw [slot];exact (range _).mpr ⟨v i,rfl⟩
  have hw:N.IsOmega (ρ.bound 0):=image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W) d.cert.hw
  have lowerRead {n:Nat}(φ:Formula 1 n)(closed:φ.FreeClosed)(a:Fin n→Fin 30):
      Formula.satisfies ρ (lr_rel_m φ (.bound 31) (zhuWinTerm ∘ a))↔
        Formula.satisfies (⟨fun i=>v (a i),fun _=>v 0⟩:Env M n) φ:=
    zhu_rank_window_full_read j (v_transitive_l I rank) range φ closed ρ (.bound 31)
      (zhuWinTerm ∘ a) rfl _ (fun i=>slot (a i))
  have hc:Formula.satisfies ρ zhuWinCert:=(lowerRead _ zhuGTGCertFormula_closed zhuWinCertSlots).mpr
    ((zhuGTGCertFormula_read Z _).mpr cl)
  have ht:Formula.satisfies ρ zhuWinTrace:=(lowerRead _ zhuGTGTraceFormula_closed zhuWinTraceSlots).mpr
    ((zhuGTGTraceFormula_read Z _).mpr tl)
  have hp:Formula.satisfies ρ zhuWinPack:=
    (rt_tuple0_sat_l W.1 ρ (zhuWinTerm ∘ zhuWinPackSlots) (.bound 27)).mpr (zhu_trace_tuple_image j d.tr.pack)
  have least':ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) (j.map b) (j.map B):=
    be.symm ▸ Be.symm ▸ least
  have hl:Formula.satisfies ρ zhuWinUpperLeast:=
    (Formula.satisfies_bind ρ _ _).mpr ((zhuStableLeastFormula_read W _ zhuCertTraceFormula_closed _).mpr least')
  have out:=zhu_rank_window_adequacy CN ρ hw above reg str rank pins hc ht hp hl
  have lt:Formula.satisfies (⟨fun i=>v (zhuWinLeastSlots i),fun _=>v 0⟩:Env M 12)
      (zhuStableLeastFormula zhuCertTraceFormula):=
    (lowerRead _ (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed) zhuWinLeastSlots).mp out
  exact ⟨b,B,be,Be,(zhuStableLeastFormula_read Z _ zhuCertTraceFormula_closed _).mp lt⟩
#print axioms zhu_rank_window_full_minimum
end UltimateL.RouteCol
