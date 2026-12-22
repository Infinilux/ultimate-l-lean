import UltimateL_WoodinLevelCapture

/-! Connect the level argument to the original object-language
target. CodedDescent is a remaining mathematical hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

section
variable {H : Structure.{0}} (Z : H.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)

/-- All the objects in the existential quantifiers are sets of H.
Only the OD test on the selected level refers to a relative model
of the smaller cut. -/
def CodedWitness (w r x : K.Domain) : Prop :=
  ∃ B T β Y f, H.MemberSubset B r.val ∧
    (∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F) ∧
    Seed (M := H) B r.val T ∧ H.IsSetFunctionFromTo I f r.val β ∧
    H.IsSetSurjectiveOnto I f r.val β ∧ Ja_d (M := H) T β Y ∧
    DefinedOn (M := H) Y x.val ∧ LevelODAt Z d k B r.val T Y

theorem CodedWitness.capture {w r g x : K.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP k)) w r) (good : TopGamma (M := K) w r g)
    (hx : K.mem x r) (h : CodedWitness Z d k w r x) : RealCapture k r g x := by
  obtain ⟨B,T,β,Y,f,sub,ub,seed,fn,onto,lev,law,od⟩ := h
  exact capture_from_coded_level Z d k real good hx od sub ub seed fn onto lev law
end

/-- Required only for nonconstructible reals of the reflected cut.
The existence of an ambient OD code alone does not prove this. -/
def CodedDescent : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l C) →
    ∀ w R A S, Baire_d (pairs C) w R → V.MemberSubset A R →
      UniversalBaire (M := V) w R A → ∀ t : Seed (M := V) A R S,
      let Z := ZFC.models_zf_l C
      let H := ZFC.models_zf_l (relativeHOD_zfc Z t.transitive)
      ∀ d : RankCut H, ∀ k : (d.model H).Models ZFC, Ultimate (ZFC.models_zf_l k) →
        ∀ v r, Baire_d (pairs k) v r → ∀ x, (d.model H).mem x r →
          ¬ L_d (M := d.model H) x → V.mem x.val.val.val R →
          Od_d (M := relativeModel Z S) x.val.val →
          CodedWitness H d (ZFC.models_zf_l k) v r x

theorem pointwise_of_coded_descent (descent : CodedDescent) :
    Derives ultimateZFC pointwiseSentence := by
  apply pointwise_iff_derives.mp
  apply woodin_iff_no_obstruction.mpr
  rintro ⟨V,C,cnt,u,w,R,A,S,hr,sub,ub,t,d,k,uk,v,r,g,real,good,x,hx,out,od,no⟩
  apply no
  apply (capture_iff_od _ real hx).mp
  by_cases con : L_d (M := d.model _) x
  · exact capture_constructible _ good con
  · have code := descent V C cnt u w R A S hr sub ub t d k uk v r real x hx con out od
    exact code.capture _ _ _ real good hx

#print axioms pointwise_of_coded_descent
end UltimateL.Intro.RankMarker
