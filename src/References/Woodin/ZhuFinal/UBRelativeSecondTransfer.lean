import UBRelativeSecondCardinal
import YesMetaZFC.SetTheory.Card.Properties.Basic
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/- If two actual full relative constructible classes have the same
members, their restricted truth for the same ambient terms agrees. -/
include Z in
theorem relative_same_class_truth {n d : Nat} (φ : Formula 1 n)
    (ρ : Env M d) (A B : Term d) (s : Fin n → Term d)
    (same : ∀ a,La_d (A.eval ρ) a ↔ La_d (B.eval ρ) a) :
    Formula.satisfies ρ (la_rel_m φ A s) ↔ Formula.satisfies ρ (la_rel_m φ B s) := by
  induction φ generalizing d with
  | falsum | truth | mem | atom => rfl
  | neg φ ih => exact not_congr (ih ρ A B s same)
  | conj φ ψ ih jh => exact and_congr (ih ρ A B s same) (jh ρ A B s same)
  | disj φ ψ ih jh => exact or_congr (ih ρ A B s same) (jh ρ A B s same)
  | imp φ ψ ih jh => exact imp_congr (ih ρ A B s same) (jh ρ A B s same)
  | iff φ ψ ih jh => exact iff_congr (ih ρ A B s same) (jh ρ A B s same)
  | existsE φ ih =>
    have next x := ih (ρ.push x) A.weaken B.weaken
      (Fin.cases .newest (fun i => (s i).weaken))
      (fun y => by simpa only [Definitional.Term.eval_weaken] using same y)
    simp only [la_rel_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      la_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    exact exists_congr fun x => and_congr (same x) (next x)
  | forallE φ ih =>
    have next x := ih (ρ.push x) A.weaken B.weaken
      (Fin.cases .newest (fun i => (s i).weaken))
      (fun y => by simpa only [Definitional.Term.eval_weaken] using same y)
    simp only [la_rel_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      la_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    exact forall_congr' fun x => imp_congr (same x) (next x)

theorem second_card_same_class {A B : M.Domain} (ta : M.TransitiveSet A) (tb : M.TransitiveSet B)
    (same : ∀ x,La_d A x ↔ La_d B x) (a : (relativeModel Z A).Domain)
    (card : SecondCard (la_model_zf_l A Z ta) a) :
    ∃ b : (relativeModel Z B).Domain,b.val=a.val ∧ SecondCard (la_model_zf_l B Z tb) b := by
  let b : (relativeModel Z B).Domain := ⟨a.val,(same _).mp a.property⟩
  let ρ : Env M 3 := ⟨fun i => [A,B,a.val].get i,fun _ => A⟩
  let η : Env (relativeModel Z A) 1 := ⟨fun _ => a,fun _ => a⟩
  let κ : Env (relativeModel Z B) 1 := ⟨fun _ => b,fun _ => b⟩
  have readA := la_rel_sat_l (ZF.models_kpi_l Z) A ta second_card_m second_card_closed η ρ
    (.bound 0) (fun _ => .bound 2) rfl (fun _ => rfl)
  have readB := la_rel_sat_l (ZF.models_kpi_l Z) B tb second_card_m second_card_closed κ ρ
    (.bound 1) (fun _ => .bound 2) rfl (fun _ => rfl)
  exact ⟨b,rfl,(second_card_sat _ κ).mp (readB.mp
    ((relative_same_class_truth Z second_card_m ρ (.bound 0) (.bound 1) (fun _ => .bound 2) same).mp
      (readA.mpr ((second_card_sat _ η).mpr card))))⟩

theorem second_card_below_limit {N : Structure.{0}} (W : N.Models ZF)
    {a κ u : N.Domain} (card : SecondCard W a) (omega : N.IsOmega u)
    (large : N.mem u κ) (limit : N.IsLimitCardinal (kp_pair_l (ZF.modelsKP W)) κ) :
    N.mem a κ := by
  obtain ⟨w,b,hw,bw,ab⟩ := card
  have eq := omega.eq_l W.1 hw
  subst w
  obtain ⟨c,cκ,cCard,uc⟩ := limit.2 u large
  have bκ : N.mem b κ := (bw.2.2 c cCard uc).elim (fun eq => eq.symm ▸ cκ)
    (fun bc => limit.1.1.transitive c cκ b bc)
  obtain ⟨d,dκ,dCard,bd⟩ := limit.2 b bκ
  exact (ab.2.2 d dCard bd).elim (fun eq => eq.symm ▸ dκ)
    (fun ad => limit.1.1.transitive d dκ a ad)

theorem enum_below_first_cardinal {N : Structure.{0}} (W : N.Models ZF) {w b a : N.Domain}
    (hw : N.IsOmega w) (first : N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP W)) b w)
    (low : N.mem a b) (nonempty : ∃ z,N.mem z a) :
    ∃ e,N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) e w a ∧
      N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) e w a := by
  let I := kp_pair_l (ZF.modelsKP W)
  obtain ⟨h,hart⟩ := ZF.exists_hartogsNumber W I w
  have wh := (hart.2 _ (hw.isOrdinal (ZF.modelsKP W))).mpr (ZF.exists_inclusionInjection W I (fun _ h => h))
  have ah : N.mem a h := (first.2.2 h (hart.isCardinal W I) wh).elim
    (fun eq => eq ▸ low) (fun bh => hart.1.transitive b bh a low)
  obtain ⟨F,inj⟩ := (hart.2 a (first.1.1.mem low)).mp ah
  obtain ⟨z,za⟩ := nonempty
  obtainₛ (point) e,ef,read := ⟪i ∈ w ↦ v ∈ a | rd_entry0_sat_l(v,i,F) ∨
    ((∀ x ∈ a,¬ rd_entry0_sat_l(x,i,F)) ∧ v = z)⟫ using I
  case value =>
    intro i iw
    by_cases hit : ∃ v,N.mem v a ∧ Rd_entry_d v i F
    · obtain ⟨v,va,vi⟩ := hit
      exact ⟨v,va,.inl vi,fun u h => h.elim
        (fun ui => inj.2 v u i vi ui) (fun no => (no.1 v va vi).elim)⟩
    · exact ⟨z,za,.inr ⟨fun x xa xi => hit ⟨x,xa,xi⟩,rfl⟩,
        fun u h => h.elim (fun ui => (hit ⟨u,inj.1.input_mem_of_pairMember ui,ui⟩).elim) (fun h => h.2.symm)⟩
  exact ⟨e,ef,fun v va => (inj.1.2.2 v va).elim fun i hi =>
    ⟨i,hi.1,(read i v).mpr ⟨hi.1,.inl hi.2⟩⟩⟩

#print axioms second_card_same_class
#print axioms second_card_below_limit
#print axioms enum_below_first_cardinal
end UltimateL.HODSeat.RelativeDegree
