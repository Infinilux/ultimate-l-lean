import ColumnZhuEffectiveEnumWitness
import ColumnZhuJointRankForward
import ColumnBinarySubset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

set_predicate ZhuCertTraceBits / zhuCertTraceBits_m (w R F b X) in M using K :=
  ⟪∀a,a∈X↔a∈R∧∃i∈w,rd_entry0_sat_l(i,a,F)∧BinaryPositive(b,i)⟫

set_predicate ZhuCertTraceBody / zhuCertTraceBody_m (w H h R NP one C W T cr cd y β X) in M using Z,J,Z.1 :=
  ⟪∃b F,ZhuGlobalCertRank(w,NP,one,C,W,T,cr,cd,y,b,β)∧
    EffEnumWitness(w,H,h,y,F)∧ZhuCertTraceBits(w,R,F,b,X)⟫

/-- β, WHOLE old R trace X, checked packet of eleven fixed objects,
and generic real y. This is the specific stable named rank formula. -/
noncomputable def zhuCertTraceFormula:Formula 1 4:=
  rt_exists_m 11 (.conj
    (rt_tuple0_m (fun i:Fin 11=>.bound ⟨i.val,by omega⟩) (.bound 13))
    (zhuCertTraceBody_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 14) (.bound 11) (.bound 12)))

theorem zhuCertTraceFormula_closed:zhuCertTraceFormula.FreeClosed:=
  (rt_exists_closed_l _).mpr ⟨rt_tuple0_closed_l _ _ (fun _=>rfl) rfl,
    zhuCertTraceBody_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

include Z in
theorem zhuCertTraceFormula_read (ρ:Env M 4):
    Formula.satisfies ρ zhuCertTraceFormula↔
      ∃a:Fin 11→M.Domain,Rt_tuple_d a (ρ.bound 2)∧
        ZhuCertTraceBody Z (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
          (a 6) (a 7) (a 8) (a 9) (a 10) (ρ.bound 3) (ρ.bound 0) (ρ.bound 1):=by
  rw [zhuCertTraceFormula,rt_exists_sat_l]
  apply exists_congr
  intro a
  let η:=rt_push_d ρ 11 a
  have new (i:Fin 11):(.bound ⟨i.val,by omega⟩:Term 15).eval η=a i:=rt_push_new_l ρ a i
  have old (i:Fin 4):(.bound ⟨11+i.val,by omega⟩:Term 15).eval η=ρ.bound i:=rt_push_old_l ρ a i
  have deck : (fun i:Fin 11=>(.bound ⟨i.val,by omega⟩:Term 15).eval η)=a:=funext new
  change Formula.satisfies η _ ↔ _
  rw [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,zhuCertTraceBody_sat_l Z K]
  have n0:(.bound 0:Term 15).eval η=a 0:=new (0:Fin 11)
  have n1:(.bound 1:Term 15).eval η=a 1:=new (1:Fin 11)
  have n2:(.bound 2:Term 15).eval η=a 2:=new (2:Fin 11)
  have n3:(.bound 3:Term 15).eval η=a 3:=new (3:Fin 11)
  have n4:(.bound 4:Term 15).eval η=a 4:=new (4:Fin 11)
  have n5:(.bound 5:Term 15).eval η=a 5:=new (5:Fin 11)
  have n6:(.bound 6:Term 15).eval η=a 6:=new (6:Fin 11)
  have n7:(.bound 7:Term 15).eval η=a 7:=new (7:Fin 11)
  have n8:(.bound 8:Term 15).eval η=a 8:=new (8:Fin 11)
  have n9:(.bound 9:Term 15).eval η=a 9:=new (9:Fin 11)
  have n10:(.bound 10:Term 15).eval η=a 10:=new (10:Fin 11)
  have o0:(.bound 11:Term 15).eval η=ρ.bound 0:=old (0:Fin 4)
  have o1:(.bound 12:Term 15).eval η=ρ.bound 1:=old (1:Fin 4)
  have o2:(.bound 13:Term 15).eval η=ρ.bound 2:=old (2:Fin 4)
  have o3:(.bound 14:Term 15).eval η=ρ.bound 3:=old (3:Fin 4)
  rw [deck,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,o0,o1,o2,o3]

include Z in
theorem zhu_cert_trace_body_pinned {a β X y:M.Domain}{v:Fin 11→M.Domain}
    (pack:Rt_tuple_d v a):
    Formula.satisfies (⟨fun i=>[β,X,a,y].get i,fun _=>a⟩:Env M 4) zhuCertTraceFormula↔
      ZhuCertTraceBody Z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (v 6) (v 7) (v 8) (v 9) (v 10) y β X:=by
  exact (zhuCertTraceFormula_read Z _).trans ⟨fun ⟨u,up,yes⟩=>rt_tuple_inj_l up pack▸yes,
    fun yes=>⟨v,pack,yes⟩⟩

include Z in
theorem zhu_cert_trace_bits_exists (w R F b:M.Domain):
    ∃X,ZhuCertTraceBits (M:=M) w R F b X:=by
  obtainₛ X,xr:=⟪a∈R | ∃i∈w,rd_entry0_sat_l(i,a,F)∧BinaryPositive(b,i)⟫
  exact ⟨X,xr⟩

include Z in
theorem zhu_cert_trace_body_unique {w H h R NP one C W T cr cd y β X Y:M.Domain}
    (tr:M.TransitiveSet H)
    (eq:∀b b',ZhuGlobalCertRank Z w NP one C W T cr cd y b β→
      ZhuGlobalCertRank Z w NP one C W T cr cd y b' β→b=b')
    (left:ZhuCertTraceBody Z w H h R NP one C W T cr cd y β X)
    (right:ZhuCertTraceBody Z w H h R NP one C W T cr cd y β Y):X=Y:=by
  obtain ⟨b,F,bc,fe,xb⟩:=left
  obtain ⟨b',F',bc',fe',yb⟩:=right
  obtain rfl:=eq b b' bc bc'
  have comp:=eff_enum_witness_unique Z tr fe fe'
  exact Z.1.eq_of_same_members X Y fun a=>(xb a).trans
    ((and_congr Iff.rfl (exists_congr fun i=>and_congr Iff.rfl (and_congr (comp i a) Iff.rfl))).trans (yb a).symm)

#print axioms zhuCertTraceFormula_read
#print axioms zhu_cert_trace_body_pinned
#print axioms zhu_cert_trace_body_unique
end UltimateL.RouteCol
