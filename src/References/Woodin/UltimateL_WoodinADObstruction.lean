import UltimateL_WoodinADCapture
import UltimateL_WoodinDescentEndToEnd
import UltimateL_Intro_TaggedAD

/-! Consequence of failure of the object-language pointwise target.
WoodinAD is the existing single-parameter determinacy input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

private theorem enumerate_submodel {V K : Structure.{0}}
    (cnt : ∃ f : Nat → V.Domain, Function.Surjective f)
    (e : K.Domain → V.Domain) (inj : Function.Injective e) :
    ∃ g : Nat → K.Domain, Function.Surjective g := by
  classical
  obtain ⟨f, hf⟩ := cnt
  obtain ⟨a⟩ := K.nonempty
  have each (n : Nat) : ∃ x : K.Domain, ∀ y, e y = f n → y = x := by
    by_cases h : ∃ y, e y = f n
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ hy => inj (hy.trans hx.symm)⟩
    · exact ⟨a, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice each
  refine ⟨g, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hf (e x)
  exact ⟨n, (hg n x hn.symm).symm⟩

/-- The same real is OD in the outer relative model but has no local
ordinal definition at *any* ZF rank height in *any* UB-generated model
of the reflected cut. The internal AD and the ordinal definition of the
corresponding level are both derived. -/
theorem no_reflecting_definition_of_failure (ad : WoodinAD)
    (fail : ¬ Derives ultimateZFC pointwiseSentence) :
    ∃ (V : Structure.{0}) (C : V.Models ZFC),
      (∃ f : Nat → V.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l C) ∧
      ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧
        UniversalBaire (M := V) w R A ∧ ∃ t : Seed (M := V) A R S,
          let H := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)
          ∃ d : RankCut H, ∃ k : (d.model H).Models ZFC,
            let K := d.model H
            let Z := ZFC.models_zf_l k
            Ultimate Z ∧ ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := K) v r g ∧
              ∃ x, K.mem x r ∧ ¬ L_d (M := K) x ∧ V.mem x.val.val.val R ∧
                Od_d (M := relativeModel (ZFC.models_zf_l C) S) x.val.val ∧
                ∀ b, K.mem b g → ∀ s, ∀ u : Seed (M := K) b r s,
                  let W := la_model_zf_l s Z u.transitive
                  ∀ c : RankCut W, (c.model W).Models ZF →
                    ∀ Y, Ja_d (M := K) s c.α.val Y → ¬ DefinedOn (M := K) Y x := by
  have obs : Obstruction := Classical.byContradiction (fun no =>
    fail (pointwise_iff_derives.mp (woodin_iff_no_obstruction.mpr no)))
  obtain ⟨V,C,cnt,ult,w,R,A,S,real,sub,ub,t,d,k,uk,gap⟩ := obs
  obtain ⟨v,r,g,hr,hg,x,hx,nl,out,od,miss⟩ := gap_not_constructible C t d k gap
  refine ⟨V,C,cnt,ult,w,R,A,S,real,sub,ub,t,d,k,uk,v,r,g,hr,hg,x,hx,nl,out,od,?_⟩
  intro b hb s u W c z Y lev law
  have small := enumerate_submodel (K := d.model _) (V := V) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  obtain ⟨sb, ub'⟩ := (hg b).mp hb
  have det := (ad_axiom_sat_l (ZF.modelsKP W)).mp (ad _ k small uk.woodins hr sb ub' u)
  exact miss ((capture_iff_od _ hr hx).mp
    (capture_at_ad_height _ u hr hg hb hx det c z lev law))

#print axioms no_reflecting_definition_of_failure
end UltimateL.Intro.RankMarker
