import UltimateL_WoodinGHFamilyAlternatives

/-! Apply the varying-witness argument to every failed real in the
reflected model. In the forcing alternative, the definable union is
universally Baire upstairs but its exact restriction fails below. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures

def GhFamilyObstruction : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ Ultimate (ZFC.models_zf_l C) ∧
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
      ∃ i : FullMap K V, (∀ b, i.map b = b.val.val.val) ∧
      ∃ v r P, Baire_d (pairs k) v r ∧ GhFailureSet k v r P ∧
        UniversalBaire (M := K) v r P ∧ (∃ x, K.mem x P) ∧
        (GhMissedRealTest B r.val U ∨
          ∀ x, K.mem x P → ∀ f g, Kc_index_d (pairs k) v f g →
          let goal := fun E => GhFixedGoal (M := L) x.val.val f.val.val g.val.val E U
          ((∀ a : GhQueryFamily B r.val U goal, ¬ GhDecidesOld B r.val U a.args a.pin) ∧
            GhBinarySolutions B r.val U goal) ∨
          ∃ (a : GhQueryFamily B r.val U goal) (E : L.Domain) (T : K.Domain),
            GhDecidesOld B r.val U a.args a.pin ∧ Od_d (M := L) E ∧
            GhFamilyUnion (M := L) U (Subtype.val ∘ a.args) a.pin E ∧ V.mem E.val Γ ∧
            (∀ b, K.mem b T ↔ K.mem b r ∧ V.mem (i.map b) E.val) ∧
            Rt_truth_d T r (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j) ∧
            ¬ UniversalBaire (M := K) v r T ∧
            ∃ Q O, Cond_order_d K Q O Q ∧ (∃ p, K.mem p Q) ∧
              ¬ GhSharedPair k C i v Q O E.val ∧
              ∃ δ Y F N M, V.IsOrdinal δ ∧ GroundPair D (i.map v) R E.val δ Y F N M ∧
                Cr_force_cover_d (M := V) (i.map Q) (i.map O) (i.map v) Y F N M)

set_option maxHeartbeats 3400000 in
theorem gh_family_obstruction_of_trace
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhFamilyObstruction := by
  obtain ⟨V,C,eqV,cnt,w,R,A,S,hr,sub,ub,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have inner := relativeHOD_inner D s.transitive
  let i : FullMap K V := {
    map := fun b => b.val.val.val
    inj := fun _ _ e => Subtype.ext (inner.inj e)
    full := fun b y => by
      constructor
      · intro h
        obtain ⟨t,ht,et⟩ := (inner.full b.val y).mp h
        exact ⟨⟨t,v_transitive_l _ d.rank _ b.property _ ht⟩,ht,et⟩
      · rintro ⟨t,ht,rfl⟩
        exact (inner.full b.val _).mpr ⟨t.val,ht,rfl⟩ }
  have range (y) : V.mem y d.X.val.val ↔ ∃ x, i.map x = y := by
    constructor
    · intro h
      obtain ⟨t,ht,et⟩ := (inner.full d.X y).mp h
      exact ⟨⟨t,ht⟩,et⟩
    · rintro ⟨x,rfl⟩
      exact (inner.full d.X _).mpr ⟨x.val,x.property,rfl⟩
  have small := gh_count_submodel cnt i.map i.inj
  obtain ⟨w',R',Γ,hr',good,law⟩ := (satisfies_trace D).mp ((eqV traceSentence).mp tr)
  obtain rfl : w' = w := hr'.1.eq_l C.1 hr.1
  obtain rfl : R' = R := baire_unique_l (pairs C) C.1 hr' hr
  obtain ⟨v,r,γ,real,top,localLaw⟩ := (satisfies_trace (ZFC.models_zf_l k)).mp
    ((eqK traceSentence).mp tr)
  obtain ⟨P,pg,pne,readP,_⟩ := gh_ambient_omission k small uk.woodins real top localLaw
  obtain ⟨_,pu⟩ := (top P).mp pg
  have ag := (good A).mpr ⟨sub,ub⟩
  let L := relativeModel D S
  let U := s.real D
  refine ⟨V,C,cnt,u,w',R',Γ,A,S,hr,good,ag,s,d,k,fun φ => (eqV φ).symm.trans (eqK φ),
    uk,i,fun _ => rfl,v,r,P,real,readP,pu,pne,?_⟩
  by_cases miss : GhMissedRealTest B r.val U
  · exact .inl miss
  right
  intro x xp f g idx goal
  obtain ⟨xr,fail⟩ := (readP x).mp xp
  let inc : FullMap K (hod_model_l B) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  have j := la_inner_l D s.transitive
  obtain ⟨ω,upper⟩ := Wadge.reflect_reals D B j (r := U) hr
  let h := ghHodIncl B
  obtain rfl : ω = v.val.val := upper.1.eq_l B.1
    (image_omega_kp_l h.map h.inj h.full HZ (ZF.modelsKP B) lower.1)
  have eq : w' = i.map v := hr.1.eq_l C.1
    (image_omega_kp_l i.map i.inj i.full (ZFC.models_zf_l k) (ZF.modelsKP D) real.1)
  have full : Baire_d (pairs C) (i.map v) R' := eq ▸ hr
  have out := real_image D i.inj i.full (ZFC.models_zf_l k) real full xr
  have up := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full real.1
  have seed := gh_fixed_relative C hr sub s (x := x.val) lower.1 up out (hod_od_l x.val.property)
  rcases gh_cut_family_alternatives B d k real upper xr idx fail seed with split | bad | other
  · exact .inl split
  · exact (miss bad).elim
  obtain ⟨a,E,T,dec,od,read,trace,test,bad⟩ := other
  have es : V.MemberSubset E.val R' := (image_subset_iff_l _ j.inj j.full).mpr
    (show L.MemberSubset E U from fun b hb => ((read b).mp hb).1)
  obtain ⟨p,T₀,pair,tc,closure⟩ := law
  let t : Seed (M := V) Γ R' T₀ := ⟨p,fun y => (pair y).trans or_comm,tc⟩
  have at' := la_transitive_l T₀ (ZF.models_kpi_l D) t.transitive (t.contains_left D) ag
  have eg := (closure E.val).mpr ⟨es,Wadge.subsets D s t at' E.val E.property⟩
  have ubE : UniversalBaire (M := V) (i.map v) R' E.val := eq ▸ ((good E.val).mp eg).2
  have exactTrace (b) : K.mem b T ↔ K.mem b r ∧ V.mem (i.map b) E.val := trace b.val
  exact .inr ⟨a,E,T,dec,od,read,eg,exactTrace,test,bad,
    gh_pair_obstruction k C i cnt range real full exactTrace ubE bad⟩

theorem gh_separation_of_no_family_obstruction (no : ¬ GhFamilyObstruction) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => no (gh_family_obstruction_of_trace cm tr))

#print axioms gh_family_obstruction_of_trace
#print axioms gh_separation_of_no_family_obstruction
end UltimateL.Intro.RankMarker
