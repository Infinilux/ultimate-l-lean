import UBRelativeDeltaBound
import YesMetaZFC.SetTheory.Card.Aleph.Recursion
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

noncomputable def second_card_m : Formula 1 1 := .existsE (.conj
  (Formula.isOmega .newest) (.existsE (.conj
    (Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1))
    (Formula.isCardinalSuccessor kpair_convention_l (.bound 2) .newest))))

theorem second_card_closed : second_card_m.FreeClosed := by
  simp -implicitDefEqProofs [second_card_m,Definitional.Formula.FreeClosed,
    Formula.isOmega,Formula.isCardinalSuccessor]

noncomputable def SecondCard {N : Structure.{0}} (W : N.Models ZF) (a : N.Domain) : Prop :=
  ∃ w b,N.IsOmega w ∧ N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP W)) b w ∧
    N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP W)) a b

theorem second_card_sat {N : Structure.{0}} (W : N.Models ZF) (ρ : Env N 1) :
    Formula.satisfies ρ second_card_m ↔ SecondCard W (ρ.bound 0) := by
  simp only [second_card_m,SecondCard,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff,Formula.satisfies_isCardinalSuccessor_iff
      (kp_pair_l (ZF.modelsKP W)) W.1]
  exact ⟨fun ⟨w,hw,b,hb,ha⟩ => ⟨w,b,hw,hb,ha⟩,fun ⟨w,b,hw,hb,ha⟩ => ⟨w,hw,b,hb,ha⟩⟩

theorem second_card_exists {N : Structure.{0}} (W : N.Models ZF) : ∃ a,SecondCard W a := by
  obtain ⟨w,hw⟩ := ZF.exists_omega W
  obtain ⟨b,bw,_⟩ := ZF.cardinalSuccessor_existsUnique W (kp_pair_l (ZF.modelsKP W)) (hw.isOrdinal (ZF.modelsKP W))
  obtain ⟨a,ab,_⟩ := ZF.cardinalSuccessor_existsUnique W (kp_pair_l (ZF.modelsKP W)) bw.1.1
  exact ⟨a,w,b,hw,bw,ab⟩

theorem second_card_unique {N : Structure.{0}} (W : N.Models ZF) {a c : N.Domain}
    (ha : SecondCard W a) (hc : SecondCard W c) : a=c := by
  obtain ⟨w,b,hw,bw,ab⟩ := ha
  obtain ⟨v,d,hv,dv,cd⟩ := hc
  have eq := hw.eq_l W.1 hv
  subst v
  have eqb := Structure.IsCardinalSuccessor.eq bw dv
  subst d
  exact Structure.IsCardinalSuccessor.eq ab cd

noncomputable def relSecondCard_m {n : Nat} (S d a : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj
    (Formula.isUnorderedPair (.bound 1) S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m (.bound 1) .newest)
      (.conj (la_m .newest a.weaken.weaken)
        (la_rel_m second_card_m .newest (fun _ => a.weaken.weaken))))))

theorem relSecondCard_closed {n : Nat} (S d a : Term n)
    (hs : S.freeSupport=[]) (hd : d.freeSupport=[]) (ha : a.freeSupport=[]) :
    (relSecondCard_m S d a).FreeClosed := by
  have ss : S.weaken.weaken.freeSupport=[] := by simpa using hs
  have dd : d.weaken.weaken.freeSupport=[] := by simpa using hd
  have aa : a.weaken.weaken.freeSupport=[] := by simpa using ha
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl ss dd,
    tc_m_freeClosed _ _ rfl rfl,la_m_freeClosed _ _ rfl aa,
    la_rel_closed_l second_card_m second_card_closed _ _ rfl (fun _ => aa)⟩

theorem relSecondCard_read {n : Nat} (ρ : Env M n) (s d a : Term n)
    {T : M.Domain} (seed : Seed (M:=M) (s.eval ρ) (d.eval ρ) T) :
    Formula.satisfies ρ (relSecondCard_m s d a) ↔
      ∃ y : (relativeModel Z T).Domain,
        y.val=a.eval ρ ∧ SecondCard (la_model_zf_l T Z seed.transitive) y := by
  let W := la_model_zf_l T Z seed.transitive
  constructor
  · intro yes
    simp only [relSecondCard_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest] at yes
    obtain ⟨p,T',pair,tc,alive,sat⟩ := yes
    -- The seed's actual uniqueness fixes the entire relativized model.
    have eq : T'=T := (show Seed (M:=M) (s.eval ρ) (d.eval ρ) T' from ⟨p,pair,tc⟩).unique Z seed
    subst T'
    let y : (relativeModel Z T).Domain := ⟨a.eval ρ,alive⟩
    let η : Env (relativeModel Z T) 1 := ⟨fun _ => y,fun _ => y⟩
    refine ⟨y,rfl,(second_card_sat W η).mp ?_⟩
    exact (la_rel_sat_l (ZF.models_kpi_l Z) T seed.transitive second_card_m second_card_closed η
      ((ρ.push p).push T) .newest (fun _ => a.weaken.weaken) rfl
      (fun _ => by simp only [Definitional.Term.eval_weaken]; rfl)).mp sat
  · rintro ⟨y,eq,yes⟩
    obtain ⟨p,pair,tc⟩ := seed
    have tr : M.TransitiveSet T := tc.1
    let η : Env (relativeModel Z T) 1 := ⟨fun _ => y,fun _ => y⟩
    have sat := (la_rel_sat_l (ZF.models_kpi_l Z) T tr second_card_m second_card_closed η
      ((ρ.push p).push T) .newest (fun _ => a.weaken.weaken) rfl
      (fun _ => by simp only [Definitional.Term.eval_weaken]; exact eq.symm)).mpr
      ((second_card_sat W η).mpr yes)
    simp only [relSecondCard_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    exact ⟨p,T,pair,tc,eq ▸ y.property,sat⟩

/-- A single actual ordinal-valued function d↦ω₂^{L(S,d)}. -/
theorem relative_second_cardinal_graph {S D : M.Domain} :
    ∃ F B,M.IsSetFunctionFromTo J F D B ∧
      ∀ d a,Rd_entry_d d a F → ∀ T (seed : Seed (M:=M) S d T),
        ∃ y : (relativeModel Z T).Domain,y.val=a ∧ SecondCard (la_model_zf_l T Z seed.transitive) y := by
  let φ : BinarySchema 1 := ⟨closedₛ[relSecondCard_closed _ _ _ rfl rfl rfl]
    relSecondCard_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have read d a {T : M.Domain} (seed : Seed (M:=M) S d T) :
      φ.denote ρ d a ↔ ∃ y : (relativeModel Z T).Domain,y.val=a ∧ SecondCard (la_model_zf_l T Z seed.transitive) y := by
    simp only [φ,schema_eval]
    exact relSecondCard_read Z ((ρ.push d).push a) (.bound 2) (.bound 1) .newest seed
  have total d : ∃ a,φ.denote ρ d a := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨a,yes⟩ := second_card_exists (la_model_zf_l T Z seed.transitive)
    exact ⟨a.val,(read d a.val seed).mpr ⟨a,rfl,yes⟩⟩
  have unique d a b (ha : φ.denote ρ d a) (hb : φ.denote ρ d b) : a=b := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨x,xa,hx⟩ := (read d a seed).mp ha
    obtain ⟨y,yb,hy⟩ := (read d b seed).mp hb
    exact xa.symm.trans ((congrArg (fun x : (relativeModel Z T).Domain => x.val)
      (second_card_unique (la_model_zf_l T Z seed.transitive) hx hy)).trans yb)
  obtain ⟨B,cover⟩ := ZF.collection_exists_d Z φ ρ D (fun d _ => total d)
  obtain ⟨F,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (source:=D) (target:=B) (fun d _ => total d)
    (fun d _ a b ha hb => unique d a b ha hb)
    (fun d a dd ha => (cover d dd).elim fun b hb => (unique d a b ha hb.2).symm ▸ hb.1)
  exact ⟨F,B,fn,fun d a da T seed => (read d a seed).mp ((law d a).mp da).2⟩

#print axioms relative_second_cardinal_graph
end UltimateL.HODSeat.RelativeDegree
