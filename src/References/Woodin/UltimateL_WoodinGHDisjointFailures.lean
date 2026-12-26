import UltimateL_WoodinGHAmbientTest

/-! The same parameter-free failure set in the two models. Both sets
are nonempty and both are UB in the outer model. Their disjointness is
stronger than a discrepancy at one specified real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C

def GhFailureSet (w R O : V.Domain) : Prop :=
  ∀ x, V.mem x O ↔ V.mem x R ∧ ¬ GhFixedPass C w R x

theorem gh_failure_set_unique {w R O P : V.Domain}
    (h : GhFailureSet C w R O) (j : GhFailureSet C w R P) : O = P :=
  C.1.eq_of_same_members _ _ fun x => (h x).trans (j x).symm

/-- The smaller set is its actual image, not an ambient reinterpretation.
In particular it is universally Baire as a subset of the outer reals. -/
def GhDisjointFailures : Prop :=
  ∃ (M : Structure.{0}) (c : M.Models ZFC),
    (∃ h : Nat → M.Domain, Function.Surjective h) ∧ Ultimate (ZFC.models_zf_l c) ∧
    ∃ w R Γ A S O, Baire_d (pairs c) w R ∧ TopGamma (M := M) w R Γ ∧
      M.mem A Γ ∧ M.mem O Γ ∧ (∃ x, M.mem x O) ∧ GhFailureSet c w R O ∧
      ∃ s : Seed (M := M) A R S,
        let HZ := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l c) s.transitive)
        ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
          Equiv M (d.model HZ) ∧ Ultimate (ZFC.models_zf_l k) ∧
          ∃ v r P, Baire_d (pairs k) v r ∧ UniversalBaire (M := d.model HZ) v r P ∧
            (∃ y, (d.model HZ).mem y P) ∧ GhFailureSet k v r P ∧
            M.mem P.val.val.val Γ ∧ (∀ x, M.mem x P.val.val.val → ¬ M.mem x O)

set_option maxHeartbeats 2400000 in
theorem gh_disjoint_failures_of_trace
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhDisjointFailures := by
  obtain ⟨V,C,eqV,cnt,w,R,A,S,hr,sub,ub,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have small := gh_count_submodel (V := V) (N := K) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  obtain ⟨w',R',Γ,hr',good,law⟩ := (satisfies_trace D).mp ((eqV traceSentence).mp tr)
  obtain rfl : w' = w := hr'.1.eq_l C.1 hr.1
  obtain rfl : R' = R := baire_unique_l (pairs C) C.1 hr' hr
  obtain ⟨O,og,one,read,miss⟩ := gh_ambient_omission C cnt u.woodins hr good law
  obtain ⟨v,r,γ,real,top,localLaw⟩ := (satisfies_trace (ZFC.models_zf_l k)).mp
    ((eqK traceSentence).mp tr)
  obtain ⟨P,pg,pne,readP,_⟩ := gh_ambient_omission k small uk.woodins real top localLaw
  obtain ⟨ps,pu⟩ := (top P).mp pg
  have ag := (good A).mpr ⟨sub,ub⟩
  refine ⟨V,C,cnt,u,w',R',Γ,A,S,O,hr,good,ag,og,one,read,s,d,k,
    fun φ => (eqV φ).symm.trans (eqK φ),uk,v,r,P,real,pu,pne,readP,?_,?_⟩
  · obtain ⟨p,T,pair,tc,closure⟩ := law
    let t : Seed (M := V) Γ R' T := ⟨p,fun y => (pair y).trans or_comm,tc⟩
    have at' := la_transitive_l T (ZF.models_kpi_l D) t.transitive (t.contains_left D) ag
    apply (closure _).mpr
    refine ⟨?_,Wadge.subsets D s t at' P.val.val.val P.val.val.property⟩
    have incl := relativeHOD_inner D s.transitive
    have realH := cut_baire_up HZ d (ZFC.models_zf_l k) real
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (incl.full P.val x).mp hx
    let y : K.Domain := ⟨b,v_transitive_l _ d.rank _ P.property _ hb⟩
    have hw : w' = v.val.val.val := hr.1.eq_l C.1
      (image_omega_kp_l _ incl.inj incl.full HZ (ZF.modelsKP D) realH.1)
    have out : Baire_d (pairs C) v.val.val.val R' := hw ▸ hr
    exact real_image D incl.inj incl.full HZ realH out (x := y.val) (ps y hb)
  · intro x hx ox
    obtain ⟨b,_,rfl⟩ := ((relativeHOD_inner D s.transitive).full P.val x).mp hx
    exact ((miss _).mp ox).2 ⟨A,S,ag,s,b,rfl⟩

theorem gh_separation_of_overlapping_failures (overlap : ¬ GhDisjointFailures) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => overlap (gh_disjoint_failures_of_trace cm tr))

#print axioms gh_failure_set_unique
#print axioms gh_disjoint_failures_of_trace
#print axioms gh_separation_of_overlapping_failures
end UltimateL.Intro.RankMarker
