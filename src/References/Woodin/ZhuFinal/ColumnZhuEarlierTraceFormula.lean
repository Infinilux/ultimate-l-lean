import ColumnZhuRankWindowFullBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

set_predicate ZhuEarlierOnly / zhuEarlierOnly_m (w NP one C F T cr cd y) in M using Z,J,Z.1 :=
  ⟪∀r a,ZhuGlobalCertRank(w,NP,one,C,F,T,cr,cd,y,r,a)→
    ∀b∈a,∃s,ZhuGlobalCertRank(w,NP,one,C,F,T,cr,cd,y,s,b)⟫

/-- Same checked trace packet and same generic name as the stable
root formula. The two first checked arguments are unused. This
protects all earlier indices without forcing unrelated coverage. -/
noncomputable def zhuEarlierTraceFormula:Formula 1 4:=
  rt_exists_m 11 (.conj
    (rt_tuple0_m (fun i:Fin 11=>.bound ⟨i.val,by omega⟩) (.bound 13))
    (zhuEarlierOnly_m (.bound 0) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 14)))

theorem zhuEarlierTraceFormula_closed:zhuEarlierTraceFormula.FreeClosed:=
  (rt_exists_closed_l _).mpr ⟨rt_tuple0_closed_l _ _ (fun _=>rfl) rfl,
    zhuEarlierOnly_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

include Z in
theorem zhuEarlierTraceFormula_read (ρ:Env M 4):
    Formula.satisfies ρ zhuEarlierTraceFormula↔
      ∃a:Fin 11→M.Domain,Rt_tuple_d a (ρ.bound 2)∧
        ZhuEarlierOnly Z (a 0) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (ρ.bound 3):=by
  rw [zhuEarlierTraceFormula,rt_exists_sat_l]
  apply exists_congr
  intro a
  let η:=rt_push_d ρ 11 a
  have new (i:Fin 11):(.bound ⟨i.val,by omega⟩:Term 15).eval η=a i:=rt_push_new_l ρ a i
  have old (i:Fin 4):(.bound ⟨11+i.val,by omega⟩:Term 15).eval η=ρ.bound i:=rt_push_old_l ρ a i
  have deck : (fun i:Fin 11=>(.bound ⟨i.val,by omega⟩:Term 15).eval η)=a:=funext new
  change Formula.satisfies η _ ↔ _
  rw [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,zhuEarlierOnly_sat_l Z]
  have n0:(.bound 0:Term 15).eval η=a 0:=new 0
  have n4:(.bound 4:Term 15).eval η=a 4:=new 4
  have n5:(.bound 5:Term 15).eval η=a 5:=new 5
  have n6:(.bound 6:Term 15).eval η=a 6:=new 6
  have n7:(.bound 7:Term 15).eval η=a 7:=new 7
  have n8:(.bound 8:Term 15).eval η=a 8:=new 8
  have n9:(.bound 9:Term 15).eval η=a 9:=new 9
  have n10:(.bound 10:Term 15).eval η=a 10:=new 10
  have o2:(.bound 13:Term 15).eval η=ρ.bound 2:=old 2
  have o3:(.bound 14:Term 15).eval η=ρ.bound 3:=old 3
  rw [deck,n0,n4,n5,n6,n7,n8,n9,n10,o2,o3]

include Z in
theorem zhu_earlier_trace_frame_read {d:ZhuJointCertDeck M Z}(p:ZhuTraceFrame Z d)
    {packet a X:M.Domain}(pk:Rt_tuple_d (p.fields Z) packet)(free:M.Domain):
    Formula.satisfies (⟨fun i=>[a,X,packet,d.y].get i,fun _=>free⟩:Env M 4) zhuEarlierTraceFormula↔
      ∀r α,ZhuJointCertDeck.Hit Z d r α→∀b,M.mem b α→∃s,ZhuJointCertDeck.Hit Z d s b:=by
  rw [zhuEarlierTraceFormula_read Z]
  constructor
  · rintro ⟨v,vr,h⟩
    obtain rfl:=rt_tuple_inj_l vr pk
    exact h
  · intro h
    exact ⟨p.fields Z,pk,h⟩

#print axioms zhu_earlier_trace_frame_read
end UltimateL.RouteCol
