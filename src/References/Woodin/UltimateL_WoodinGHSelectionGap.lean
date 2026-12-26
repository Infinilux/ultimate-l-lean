import UltimateL_WoodinGHSelectedFixed

/-! The reflected obstruction is simultaneous in the failed reals.
Each has an actual upper solution. It suffices to select for one real
in this nonempty UB set, with one pair of indices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures

def GhSelectionGap : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R Γ A S, Baire_d (pairs C) w R ∧ TopGamma (M := V) w R Γ ∧ V.mem A Γ ∧
      ∃ s : Seed (M := V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D s.transitive
      let L := relativeModel D S
      let U := s.real D
      let HZ := ZFC.models_zf_l (hod_zfc B)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
      let K := d.model HZ
      Equiv V K ∧ Ultimate (ZFC.models_zf_l k) ∧
      K.SatisfiesSentence traceSentence ∧
      ∃ v r P, Baire_d (pairs k) v r ∧ GhFailureSet k v r P ∧
        UniversalBaire (M := K) v r P ∧ (∃ x, K.mem x P) ∧
        Baire_d (kp_pair_l (ZF.modelsKP B)) v.val.val U ∧
        ∀ x, K.mem x P → ∀ f g, Kc_index_d (pairs k) v f g →
          (∃ E, L.MemberSubset E U ∧ GhFixedGoal (M := L) x.val.val f.val.val g.val.val E U) ∧
          ¬ GhSelectedFixed B d v r x f g U

set_option maxHeartbeats 3400000 in
theorem gh_selection_gap_of_trace
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhSelectionGap := by
  obtain ⟨V,C,eqV,cnt,w,R,A,S,hr,sub,ub,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have inner := relativeHOD_inner D s.transitive
  have small := gh_count_submodel (V := V) (N := K) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have countH := gh_count_submodel (V := V) (N := hod_model_l B) cnt
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  obtain ⟨w',R',Γ,hr',good,_⟩ := (satisfies_trace D).mp ((eqV traceSentence).mp tr)
  obtain rfl : w' = w := hr'.1.eq_l C.1 hr.1
  obtain rfl : R' = R := baire_unique_l (pairs C) C.1 hr' hr
  obtain ⟨v,r,γ,real,top,localLaw⟩ := (satisfies_trace (ZFC.models_zf_l k)).mp
    ((eqK traceSentence).mp tr)
  obtain ⟨P,pg,pne,readP,_⟩ := gh_ambient_omission k small uk.woodins real top localLaw
  obtain ⟨_,pu⟩ := (top P).mp pg
  have ag := (good A).mpr ⟨sub,ub⟩
  let L := relativeModel D S
  let U := s.real D
  let inc : FullMap K (hod_model_l B) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  have j := la_inner_l D s.transitive
  obtain ⟨ω,upper⟩ := Wadge.reflect_reals D B j (r := U) hr
  let h := ghHodIncl B
  obtain rfl : ω = v.val.val := upper.1.eq_l B.1
    (image_omega_kp_l h.map h.inj h.full HZ (ZF.modelsKP B) lower.1)
  refine ⟨V,C,cnt,(eqV traceSentence).mp tr,u,w',R',Γ,A,S,hr,good,ag,s,d,k,
    fun φ => (eqV φ).symm.trans (eqK φ),uk,(eqK traceSentence).mp tr,
    v,r,P,real,readP,pu,pne,upper,?_⟩
  intro x xp f g idx
  obtain ⟨xr,fail⟩ := (readP x).mp xp
  have eq : w' = v.val.val.val := hr.1.eq_l C.1
    (image_omega_kp_l _ inner.inj inner.full HZ (ZF.modelsKP D) lower.1)
  have full : Baire_d (pairs C) v.val.val.val R' := eq ▸ hr
  have out := real_image D inner.inj inner.full HZ lower full (x := x.val) xr
  have up := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full real.1
  exact ⟨gh_fixed_relative C hr sub s (x := x.val) lower.1 up out (hod_od_l x.val.property),
    fun yes => fail (gh_pass_of_selected_fixed B d k countH real upper xr idx yes)⟩

theorem gh_separation_of_no_selection_gap (no : ¬ GhSelectionGap) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => no (gh_selection_gap_of_trace cm tr))

#print axioms gh_selection_gap_of_trace
#print axioms gh_separation_of_no_selection_gap
end UltimateL.Intro.RankMarker
