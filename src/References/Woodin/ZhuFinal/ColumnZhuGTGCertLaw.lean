import ColumnZhuGTGEvaluatedBridge
import ColumnZhuBadPackTruthFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

/-- All fixed certificate information (including both actual BAD
ranks) is a single finite native query, with every marked original
field read literally. No guessed rank or generic truth is used. -/
set_predicate ZhuGTGCertLaw / zhuGTGCertLaw_m (U w z L P Q C F T NP one cr cd) in M using Z,I,Z.1,K :=
  ⟪ZhuDeckDecode(U,w,L,P,Q,C,F,T,NP,one,cr,cd) ∧
    ZhuBasicDeckLaw(w,F,T,NP,one) ∧ z∈w ∧ ¬z=one ∧
    ZhuBadPackExists(w,L,P,Q,C,NP,one,one,T) ∧
    ZhuBadPackExists(w,L,P,Q,C,NP,one,z,T)⟫

noncomputable def zhuGTGCertFormula : Formula 1 13 :=
  zhuGTGCertLaw_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)

theorem zhuGTGCertFormula_closed:zhuGTGCertFormula.FreeClosed :=
  zhuGTGCertLaw_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuGTGCertFormula_read (ρ:Env M 13):
    Formula.satisfies ρ zhuGTGCertFormula↔ZhuGTGCertLaw Z
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6)
      (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11) (ρ.bound 12):=
  zhuGTGCertLaw_sat_l Z ρ ..

include Z in
theorem zhu_gtg_cert_law {w U z:M.Domain}(d:ZhuCheckedCertDeck Z w U z)
    (on:∃v,M.mem v d.one):
    ZhuGTGCertLaw Z U w z d.lam d.P d.Q d.C d.F d.T d.NP d.one d.cr d.cd:=
  ⟨d.decode,⟨d.np,d.tree,d.oneMem,on⟩,d.zw,(fun h=>d.ne (Z.1.eq_of_same_members _ _ h)),
    (zhu_bad_pack_exists_read Z).mpr ⟨d.badEq⟩,
    (zhu_bad_pack_exists_read Z).mpr ⟨d.badStrict⟩⟩

include Z in
theorem zhu_gtg_cert_read {U w z L P Q C F T NP one cr cd:M.Domain}
    (law:ZhuGTGCertLaw Z U w z L P Q C F T NP one cr cd):
    ∃d:ZhuCheckedCertDeck Z w U z,
      d.lam=L∧d.P=P∧d.Q=Q∧d.C=C∧d.F=F∧d.T=T∧d.NP=NP∧d.one=one∧d.cr=cr∧d.cd=cd:=by
  obtain ⟨de,ba,zw,ne,eq,st⟩:=law
  obtain ⟨U0,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,maps⟩:=de
  obtain ⟨rf,df,rr,dr⟩:=maps
  obtain ⟨p⟩:=(zhu_bad_pack_exists_read Z (F:=F)).mp eq
  obtain ⟨q⟩:=(zhu_bad_pack_exists_read Z (F:=F)).mp st
  exact ⟨⟨L,P,Q,C,F,T,NP,one,cr,cd,⟨U0,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,rf,df,rr,dr⟩,
    hw,ol,ba.1,⟨pp,qp,cp,fn0_function_l K rf,fn0_function_l K df,rr,dr⟩,
    fs,ba.2.1,zw,ba.2.2.1,(fun h=>ne (fun v=>h ▸ Iff.rfl)),p,q⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms zhuGTGCertFormula_read
#print axioms zhu_gtg_cert_law
#print axioms zhu_gtg_cert_read
end UltimateL.RouteCol
