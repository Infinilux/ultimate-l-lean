import UBVopenkaHartogsIndex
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

noncomputable def vp_cut_m : Formula 1 2 := vpHartogsCut_m (.bound 0) (.bound 1)
theorem vp_cut_closed : vp_cut_m.FreeClosed := vpHartogsCut_m_freeClosed _ _ rfl rfl

noncomputable def vp_rel_cut_m {n : Nat} (S d a : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj
    (Formula.isUnorderedPair (.bound 1) S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m (.bound 1) .newest)
      (.conj (la_m .newest a.weaken.weaken)
        (la_rel_m vp_cut_m .newest (fun i => [d.weaken.weaken,a.weaken.weaken].get i))))))

theorem vp_rel_cut_closed {n : Nat} (S d a : Term n)
    (hs : S.freeSupport=[]) (hd : d.freeSupport=[]) (ha : a.freeSupport=[]) :
    (vp_rel_cut_m S d a).FreeClosed := by
  have ss : S.weaken.weaken.freeSupport=[] := by simpa using hs
  have dd : d.weaken.weaken.freeSupport=[] := by simpa using hd
  have aa : a.weaken.weaken.freeSupport=[] := by simpa using ha
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl ss dd,
    tc_m_freeClosed _ _ rfl rfl,la_m_freeClosed _ _ rfl aa,
    la_rel_closed_l vp_cut_m vp_cut_closed _ _ rfl
      (Fin.cases dd (Fin.cases aa (fun i=>i.elim0)))⟩

theorem vp_rel_cut_read {n : Nat} (ρ : Env M n) (s d a : Term n)
    {T : M.Domain} (seed : Seed (M:=M) (s.eval ρ) (d.eval ρ) T) :
    Formula.satisfies ρ (vp_rel_cut_m s d a) ↔
      ∃ y : (relativeModel Z T).Domain,
        y.val=a.eval ρ ∧ VpHartogsCut (la_model_zf_l T Z seed.transitive)
          ⟨d.eval ρ,seed.contains_right Z⟩ y := by
  let W := la_model_zf_l T Z seed.transitive
  have localRead (η : Env (relativeModel Z T) 2) :
    Formula.satisfies η vp_cut_m ↔ VpHartogsCut W (η.bound 0) (η.bound 1) := by
    exact vpHartogsCut_sat_l W W.1 η (.bound 0) (.bound 1)
  constructor
  · intro yes
    simp only [vp_rel_cut_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest] at yes
    obtain ⟨p,T',pair,tc,alive,sat⟩ := yes
    have eq : T'=T := (show Seed (M:=M) (s.eval ρ) (d.eval ρ) T' from ⟨p,pair,tc⟩).unique Z seed
    subst T'
    let y : (relativeModel Z T).Domain := ⟨a.eval ρ,alive⟩
    let b : (relativeModel Z T).Domain := ⟨d.eval ρ,seed.contains_right Z⟩
    let η : Env (relativeModel Z T) 2 := ⟨fun i=>[b,y].get i,fun _=>y⟩
    exact ⟨y,rfl,(localRead η).mp ((la_rel_sat_l (ZF.models_kpi_l Z) T seed.transitive
      vp_cut_m vp_cut_closed η ((ρ.push p).push T) .newest
      (fun i=>[d.weaken.weaken,a.weaken.weaken].get i) rfl
      (Fin.cases (by change d.weaken.weaken.eval ((ρ.push p).push T)=d.eval ρ; simp only [Definitional.Term.eval_weaken])
        (Fin.cases (by change a.weaken.weaken.eval ((ρ.push p).push T)=a.eval ρ; simp only [Definitional.Term.eval_weaken]) (fun i=>i.elim0)))).mp sat)⟩
  · rintro ⟨y,eq,yes⟩
    obtain ⟨p,pair,tc⟩ := seed
    have tr : M.TransitiveSet T := tc.1
    let b : (relativeModel Z T).Domain := ⟨d.eval ρ,(show Seed (M:=M) (s.eval ρ) (d.eval ρ) T from ⟨p,pair,tc⟩).contains_right Z⟩
    let η : Env (relativeModel Z T) 2 := ⟨fun i=>[b,y].get i,fun _=>y⟩
    have sat := (la_rel_sat_l (ZF.models_kpi_l Z) T tr vp_cut_m vp_cut_closed η
      ((ρ.push p).push T) .newest (fun i=>[d.weaken.weaken,a.weaken.weaken].get i) rfl
      (Fin.cases (by change d.weaken.weaken.eval ((ρ.push p).push T)=d.eval ρ; simp only [Definitional.Term.eval_weaken])
        (Fin.cases (by change a.weaken.weaken.eval ((ρ.push p).push T)=y.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,eq]) (fun i=>i.elim0)))).mpr
      ((localRead η).mpr yes)
    simp only [vp_rel_cut_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    exact ⟨p,T,pair,tc,eq ▸ y.property,sat⟩

noncomputable def VpCutGraph (S D B F : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J F D B ∧
    ∀ d a,Rd_entry_d d a F → ∀ T (seed : Seed (M:=M) S d T),
      ∃ y : (relativeModel Z T).Domain,y.val=a ∧
        VpHartogsCut (la_model_zf_l T Z seed.transitive) ⟨d,seed.contains_right Z⟩ y

/-- Actual internal graph d ↦ Hartogs(P(P(d))) as computed in L(S,d),
formed by collection and functional replacement. No real choice. -/
theorem vp_relative_cut_graph {S D : M.Domain} : ∃ F B,VpCutGraph Z S D B F := by
  let φ : BinarySchema 1 := ⟨closedₛ[vp_rel_cut_closed _ _ _ rfl rfl rfl]
    vp_rel_cut_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>S,fun _=>S⟩
  have read d a {T : M.Domain} (seed : Seed (M:=M) S d T) :
    φ.denote ρ d a ↔ ∃ y : (relativeModel Z T).Domain,y.val=a ∧
      VpHartogsCut (la_model_zf_l T Z seed.transitive) ⟨d,seed.contains_right Z⟩ y := by
    simp only [φ,schema_eval]
    exact vp_rel_cut_read Z ((ρ.push d).push a) (.bound 2) (.bound 1) .newest seed
  have total d : ∃ a,φ.denote ρ d a := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨a,h⟩ := vp_hartogs_cut_exists (la_model_zf_l T Z seed.transitive) ⟨d,seed.contains_right Z⟩
    exact ⟨a.val,(read d a.val seed).mpr ⟨a,rfl,h⟩⟩
  have unique d a b (ha : φ.denote ρ d a) (hb : φ.denote ρ d b) : a=b := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨x,xa,hx⟩ := (read d a seed).mp ha
    obtain ⟨y,yb,hy⟩ := (read d b seed).mp hb
    exact xa.symm.trans ((congrArg (fun x : (relativeModel Z T).Domain=>x.val)
      (vp_hartogs_cut_unique (la_model_zf_l T Z seed.transitive) hx hy)).trans yb)
  obtain ⟨B,cover⟩ := ZF.collection_exists_d Z φ ρ D (fun d _=>total d)
  obtain ⟨F,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (source:=D) (target:=B) (fun d _=>total d)
    (fun d _ a b ha hb => unique d a b ha hb)
    (fun d a dd ha => (cover d dd).elim fun b hb => (unique d a b ha hb.2).symm ▸ hb.1)
  exact ⟨F,B,fn,fun d a da T seed => (read d a seed).mp ((law d a).mp da).2⟩

theorem vp_relative_cut_ordinal {S D B F d a : M.Domain}
    (graph : VpCutGraph Z S D B F) (da : Rd_entry_d d a F) :
    M.IsOrdinal a ∧ ∃ t,M.mem t a := by
  obtain ⟨T,seed⟩ := seed_exists Z S d
  obtain ⟨y,eq,cut⟩ := graph.2 d a da T seed
  let W := la_model_zf_l T Z seed.transitive
  let e : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨oa,t,ty⟩ := vp_hartogs_cut_ordinal W cut
  exact ⟨eq ▸ (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp oa,
    t.val,eq ▸ ty⟩

#print axioms vp_relative_cut_graph
#print axioms vp_relative_cut_ordinal
end UltimateL.HODSeat.RelativeDegree.Vopenka
