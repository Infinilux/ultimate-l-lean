import ColumnZhuCanonicalCutExists
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

noncomputable def vpCanonLocalCode_m {n : Nat} (S d B w c : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj
    (Formula.isUnorderedPair (.bound 1) S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m (.bound 1) .newest)
      (.conj (la_m .newest B.weaken.weaken)
        (.conj (la_m .newest w.weaken.weaken)
          (vp_rel_codeat_m S.weaken.weaken d.weaken.weaken B.weaken.weaken w.weaken.weaken c.weaken.weaken))))))

@[simp] theorem vpCanonLocalCode_m_freeClosed {n : Nat} (S d B w c : Term n)
    (hs : S.freeSupport=[]) (hd : d.freeSupport=[]) (hb : B.freeSupport=[])
    (hw : w.freeSupport=[]) (hc : c.freeSupport=[]) : (vpCanonLocalCode_m S d B w c).FreeClosed := by
  have ss : S.weaken.weaken.freeSupport=[] := by simpa using hs
  have dd : d.weaken.weaken.freeSupport=[] := by simpa using hd
  have bb : B.weaken.weaken.freeSupport=[] := by simpa using hb
  have ww : w.weaken.weaken.freeSupport=[] := by simpa using hw
  have cc : c.weaken.weaken.freeSupport=[] := by simpa using hc
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl ss dd,tc_m_freeClosed _ _ rfl rfl,
    la_m_freeClosed _ _ rfl bb,la_m_freeClosed _ _ rfl ww,vp_rel_codeat_closed _ _ _ _ _ ss dd bb ww cc⟩

noncomputable def VpCanonLocalCode (S d B w c : M.Domain) : Prop :=
  ∃ T,∃ seed : Seed (M:=M) S d T,
    ∃ (b v y : (relativeModel Z T).Domain),b.val=B ∧ v.val=w ∧ y.val=c ∧
      VpCodeAt (la_model_zf_l T Z seed.transitive) ⟨S,seed.contains_left Z⟩ b v y

theorem vp_canon_local_code_sat_l {n} (ρ : Env M n) (S d B w c : Term n) :
    Formula.satisfies ρ (vpCanonLocalCode_m S d B w c) ↔
      VpCanonLocalCode Z (S.eval ρ) (d.eval ρ) (B.eval ρ) (w.eval ρ) (c.eval ρ) := by
  constructor
  · intro h
    simp only [vpCanonLocalCode_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest] at h
    obtain ⟨p,T,pair,tc,bl,wl,yes⟩ := h
    let seed : Seed (M:=M) (S.eval ρ) (d.eval ρ) T := ⟨p,pair,tc⟩
    let b : (relativeModel Z T).Domain := ⟨B.eval ρ,bl⟩
    let v : (relativeModel Z T).Domain := ⟨w.eval ρ,wl⟩
    have eqS : S.weaken.weaken.eval ((ρ.push p).push T)=S.eval ρ := by simp only [Definitional.Term.eval_weaken]
    have eqd : d.weaken.weaken.eval ((ρ.push p).push T)=d.eval ρ := by simp only [Definitional.Term.eval_weaken]
    have seed' : Seed (M:=M) (S.weaken.weaken.eval ((ρ.push p).push T))
      (d.weaken.weaken.eval ((ρ.push p).push T)) T := by simpa only [eqS,eqd] using seed
    obtain ⟨y,yc,hy⟩ := (vp_rel_codeat_read Z ((ρ.push p).push T)
      S.weaken.weaken d.weaken.weaken B.weaken.weaken w.weaken.weaken c.weaken.weaken seed' b v
      (by simp only [b,Definitional.Term.eval_weaken]) (by simp only [v,Definitional.Term.eval_weaken])).mp yes
    exact ⟨T,seed,b,v,y,rfl,rfl,by simpa only [Definitional.Term.eval_weaken] using yc,
      by simpa only [eqS] using hy⟩
  · rintro ⟨T,⟨p,pair,tc⟩,b,v,y,eb,ev,ey,hy⟩
    simp only [vpCanonLocalCode_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    refine ⟨p,T,pair,tc,eb ▸ b.property,ev ▸ v.property,?_⟩
    have eqS : S.weaken.weaken.eval ((ρ.push p).push T)=S.eval ρ := by simp only [Definitional.Term.eval_weaken]
    have eqd : d.weaken.weaken.eval ((ρ.push p).push T)=d.eval ρ := by simp only [Definitional.Term.eval_weaken]
    have seed : Seed (M:=M) (S.weaken.weaken.eval ((ρ.push p).push T))
      (d.weaken.weaken.eval ((ρ.push p).push T)) T := by
      simpa only [eqS,eqd] using (show Seed (M:=M) (S.eval ρ) (d.eval ρ) T from ⟨p,pair,tc⟩)
    apply (vp_rel_codeat_read Z ((ρ.push p).push T)
      S.weaken.weaken d.weaken.weaken B.weaken.weaken w.weaken.weaken c.weaken.weaken seed b v
      (by simpa only [Definitional.Term.eval_weaken] using eb)
      (by simpa only [Definitional.Term.eval_weaken] using ev)).mpr
    exact ⟨y,by simpa only [Definitional.Term.eval_weaken] using ey,by simpa only [eqS] using hy⟩

set_predicate_rule vpCanonLocalCodeRule := vp_canon_local_code_sat_l

include Z in
theorem vp_canon_local_code_unique {S d B w a b : M.Domain}
    (ha : VpCanonLocalCode Z S d B w a) (hb : VpCanonLocalCode Z S d B w b) : a=b := by
  obtain ⟨T,s,ba,v,x,eb,ev,xa,hx⟩ := ha
  obtain ⟨U,s',bb,v',y,eb',ev',yb,hy⟩ := hb
  have eq := s'.unique Z s
  subst U
  have eqb : bb=ba := Subtype.ext (eb'.trans eb.symm)
  have eqv : v'=v := Subtype.ext (ev'.trans ev.symm)
  subst bb
  subst v'
  exact xa.symm.trans ((congrArg (fun t : (relativeModel Z T).Domain=>t.val)
    (vp_code_at_unique (la_model_zf_l T Z s.transitive) hx hy)).trans yb)

set_predicate VpCanonCF / vpCanonCF_m (S A w D I cf) in M using Z,Z.1,J :=
  ⟪∃ B K,Formula.satisfies_isFunctionFromTo_iff(I,D,B) ∧
    Formula.satisfies_isFunctionFromTo_iff(cf,D,K) ∧
    (∀ d b,rd_entry0_sat_l(d,b,I) → ∀ y,y ∈ b ↔ y ∈ A ∧ y ∈ d) ∧
    (∀ d ∈ D,∀ c,rd_entry0_sat_l(d,c,cf) ↔ ∃ b,rd_entry0_sat_l(d,b,I) ∧ vp_canon_local_code_sat_l(S,d,b,w,c))⟫

#print axioms vp_canon_local_code_sat_l
#print axioms vp_canon_local_code_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

