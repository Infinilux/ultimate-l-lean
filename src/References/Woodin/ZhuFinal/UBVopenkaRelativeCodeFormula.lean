import UBVopenkaPackedCode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

noncomputable def vp_codeat_m : Formula 1 4 :=
  vpCodeAt_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
theorem vp_codeat_closed : vp_codeat_m.FreeClosed :=
  vpCodeAt_m_freeClosed _ _ _ _ rfl rfl rfl rfl

noncomputable def vp_rel_codeat_m {n : Nat} (S d B w c : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj
    (Formula.isUnorderedPair (.bound 1) S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m (.bound 1) .newest)
      (.conj (la_m .newest c.weaken.weaken)
        (la_rel_m vp_codeat_m .newest
          (fun i=>[S.weaken.weaken,B.weaken.weaken,w.weaken.weaken,c.weaken.weaken].get i))))))

theorem vp_rel_codeat_closed {n : Nat} (S d B w c : Term n)
    (hs : S.freeSupport=[]) (hd : d.freeSupport=[]) (hb : B.freeSupport=[])
    (hw : w.freeSupport=[]) (hc : c.freeSupport=[]) :
    (vp_rel_codeat_m S d B w c).FreeClosed := by
  have ss : S.weaken.weaken.freeSupport=[] := by simpa using hs
  have dd : d.weaken.weaken.freeSupport=[] := by simpa using hd
  have bb : B.weaken.weaken.freeSupport=[] := by simpa using hb
  have ww : w.weaken.weaken.freeSupport=[] := by simpa using hw
  have cc : c.weaken.weaken.freeSupport=[] := by simpa using hc
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl ss dd,
    tc_m_freeClosed _ _ rfl rfl,la_m_freeClosed _ _ rfl cc,
    la_rel_closed_l vp_codeat_m vp_codeat_closed _ _ rfl
      (Fin.cases ss (Fin.cases bb (Fin.cases ww (Fin.cases cc (fun i=>i.elim0)))))⟩

theorem vp_rel_codeat_read {n : Nat} (ρ : Env M n) (s d B w c : Term n)
    {T : M.Domain} (seed : Seed (M:=M) (s.eval ρ) (d.eval ρ) T)
    (B' v : (relativeModel Z T).Domain) (eB : B'.val=B.eval ρ) (ev : v.val=w.eval ρ) :
    Formula.satisfies ρ (vp_rel_codeat_m s d B w c) ↔
      ∃ y : (relativeModel Z T).Domain,
        y.val=c.eval ρ ∧ VpCodeAt (la_model_zf_l T Z seed.transitive)
          ⟨s.eval ρ,seed.contains_left Z⟩ B' v y := by
  let W := la_model_zf_l T Z seed.transitive
  have localRead (η : Env (relativeModel Z T) 4) :
    Formula.satisfies η vp_codeat_m ↔ VpCodeAt W (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) :=
    vpCodeAt_sat_l W η (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  constructor
  · intro yes
    simp only [vp_rel_codeat_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest] at yes
    obtain ⟨p,T',pair,tc,alive,sat⟩ := yes
    have eq : T'=T := (show Seed (M:=M) (s.eval ρ) (d.eval ρ) T' from ⟨p,pair,tc⟩).unique Z seed
    subst T'
    let y : (relativeModel Z T).Domain := ⟨c.eval ρ,alive⟩
    let b : (relativeModel Z T).Domain := ⟨s.eval ρ,seed.contains_left Z⟩
    let η : Env (relativeModel Z T) 4 := ⟨fun i=>[b,B',v,y].get i,fun _=>y⟩
    exact ⟨y,rfl,(localRead η).mp ((la_rel_sat_l (ZF.models_kpi_l Z) T seed.transitive
      vp_codeat_m vp_codeat_closed η ((ρ.push p).push T) .newest
      (fun i=>[s.weaken.weaken,B.weaken.weaken,w.weaken.weaken,c.weaken.weaken].get i) rfl
      (Fin.cases (by change s.weaken.weaken.eval ((ρ.push p).push T)=s.eval ρ; simp only [Definitional.Term.eval_weaken])
        (Fin.cases (by change B.weaken.weaken.eval ((ρ.push p).push T)=B'.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,eB])
        (Fin.cases (by change w.weaken.weaken.eval ((ρ.push p).push T)=v.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,ev])
        (Fin.cases (by change c.weaken.weaken.eval ((ρ.push p).push T)=c.eval ρ; simp only [Definitional.Term.eval_weaken]) (fun i=>i.elim0)))))).mp sat)⟩
  · rintro ⟨y,eq,yes⟩
    obtain ⟨p,pair,tc⟩ := seed
    have tr : M.TransitiveSet T := tc.1
    let b : (relativeModel Z T).Domain := ⟨s.eval ρ,(show Seed (M:=M) (s.eval ρ) (d.eval ρ) T from ⟨p,pair,tc⟩).contains_left Z⟩
    let η : Env (relativeModel Z T) 4 := ⟨fun i=>[b,B',v,y].get i,fun _=>y⟩
    have sat := (la_rel_sat_l (ZF.models_kpi_l Z) T tr vp_codeat_m vp_codeat_closed η
      ((ρ.push p).push T) .newest
      (fun i=>[s.weaken.weaken,B.weaken.weaken,w.weaken.weaken,c.weaken.weaken].get i) rfl
      (Fin.cases (by change s.weaken.weaken.eval ((ρ.push p).push T)=s.eval ρ; simp only [Definitional.Term.eval_weaken])
        (Fin.cases (by change B.weaken.weaken.eval ((ρ.push p).push T)=B'.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,eB])
        (Fin.cases (by change w.weaken.weaken.eval ((ρ.push p).push T)=v.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,ev])
        (Fin.cases (by change c.weaken.weaken.eval ((ρ.push p).push T)=y.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,eq]) (fun i=>i.elim0)))))).mpr
        ((localRead η).mpr yes)
    simp only [vp_rel_codeat_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    exact ⟨p,T,pair,tc,eq ▸ y.property,sat⟩

#print axioms vp_rel_codeat_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
