import UltimateL_WoodinGHUnionTestOrigin

/-! Localized obstruction in an actual UB-generated model. No elementarity assertion is made for the pulled-back HOD cut. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


def GhUnionNativeCounterexample : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧
    Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧ UniversalBaire (M:=V) w R A ∧
      ∃ t : Seed (M:=V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D t.transitive
      let L := relativeModel D S
      let U := t.real D
      ∃ v θ I x f g : L.Domain, v.val=w ∧
        GhIndexedGap B v U θ I x f g ∧ GhGeneratingTests (M:=L) U x f g

set_option maxHeartbeats 3300000 in
theorem gh_union_native_counterexample (bad : GhUnionTestOrigin) :
    GhUnionNativeCounterexample := by
  obtain ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,d,k,_,_,_,v,r,P,_,_,_,x,_,f,g,_,θ,I,gap⟩ := bad
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let h := la_inner_l D t.transitive
  obtain ⟨Y,U,yr,seed,all⟩ := gap.generator
  obtain ⟨E,T,pt⟩ := gh_principal_point_of_od B gap.real gap.dc gap.theta yr seed all
    gap.finite gap.minimum gap.xr gap.od
  obtain ⟨er,eu,v',θ',I',x',f',g',ev,_,_,_,gap',gen⟩ :=
    gh_union_native_principal C real sub t tr ub gap pt
  have ow : v.val.val.val = w :=
    KP.kp_omega_image_eq_l (ZF.modelsKP B) (ZF.modelsKP D) Subtype.val h.inj h.full gap.real.1 real.1
  exact ⟨V,C,cnt,tr,u,w,R,E.val,T.val,real,er,eu,pt.2.1.image D B h,
    v',θ',I',x',f',g',ev.trans ow,gap',gen⟩

theorem gh_union_separation_of_no_native_counterexample (no : ¬ GhUnionNativeCounterexample) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests fun bad =>
    no (gh_union_native_counterexample (gh_union_test_origin bad))

theorem gh_union_separation_of_native_reduction
    (reduce : GhTraced fun W R => ∀ w θ I x f g, GhIndexedGap W w R θ I x f g →
      GhGeneratingTests R x f g →
      ∃ E, GhFixedGoal x f g E R ∧ GhTwoSuslin W w R E) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_union_separation_of_no_native_counterexample
  rintro ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,v,θ,I,x,f,g,_,gap,gen⟩
  let B := la_model_zf_l S (ZFC.models_zf_l C) t.transitive
  obtain ⟨E,yes,two⟩ := reduce V C cnt u.woodins tr real sub ub t v θ I x f g gap gen
  exact gap.miss ⟨decode,decode_closed,E,yes,(gh_martin_two_suslin B gap.real gap.ad gap.dc gap.theta two).1⟩

#print axioms gh_union_native_counterexample
#print axioms gh_union_separation_of_no_native_counterexample
#print axioms gh_union_separation_of_native_reduction
end UltimateL.Intro.RankMarker
