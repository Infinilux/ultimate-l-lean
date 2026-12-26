import CommonTailTransfer
import ActualCommonTheta
import OrdGameCommonAlphabet
import RouteFOneProjection
import TraceOmegaGammaClosure
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem actual_all_trace_sets_have_trees {w R Γ T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (big : Seed (M:=M) Γ R T) :
    let D := relativeModel Z T
    let W := la_model_zf_l T Z big.transitive
    ∀ (v : D.Domain), D.IsOmega v → ∀ B : D.Domain, D.MemberSubset B (big.real Z) →
      ∃ κ, D.IsOrdinal κ ∧ GhOrdinaryProjection W v κ B := by
  intro D W v hv B sub
  let u := la_inner_l Z big.transitive
  let e : FullMap D M := ⟨Subtype.val,u.inj,u.full⟩
  have bs : M.MemberSubset B.val R := by
    intro y yb
    obtain ⟨b,bb,rfl⟩ := (e.full B y).mp yb
    exact sub b bb
  obtain ⟨p,T',pt,tc,law⟩ := tr
  let big' : Seed (M:=M) Γ R T' := ⟨p,fun t=>(pt t).trans or_comm,tc⟩
  obtain rfl := big.unique Z big'
  have ub := ((top B.val).mp ((law B.val).mpr ⟨bs,B.property⟩)).2
  obtain ⟨S,s⟩ := seed_exists Z B.val R
  obtain ⟨_,f,inc,_,trees⟩ := gh_trace_common_ad_scale_cover_l C count pc real top
    ⟨p,T,pt,tc,law⟩ bs ub s big
  let a : (relativeModel Z S).Domain := ⟨B.val,s.contains_left Z⟩
  have eq : f.map a=B := Subtype.ext (inc a)
  obtain ⟨w',κ,Q,F,U,b,ok,q,fs,ut,rd⟩ := trees a (fun y hy=>bs y.val hy)
  obtain rfl := b.1.eq_l W.1 hv
  exact ⟨κ,ok,Q,F,U,q,fs,ut,fun y _=>(rd y).trans (eq ▸ Iff.rfl)⟩

theorem actual_common_two_signed_trees {w R Γ T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (big : Seed (M:=M) Γ R T) :
    let D := relativeModel Z T
    let W := la_model_zf_l T Z big.transitive
    ∀ (v η g E : D.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v (big.real Z) →
      Theta (kp_pair_l (ZF.modelsKP W)) (big.real Z) η → D.mem g η →
      D.MemberSubset E (big.real Z) → ∃ κ F, D.mem g κ ∧ D.mem κ η ∧ Cm_d (big.real Z) E F ∧
        GhOrdinaryProjection W v κ E ∧ GhOrdinaryProjection W v κ F := by
  intro D W v η g E reals th gη sub
  let R' := big.real Z
  obtainₛ F,neg := ⟪x ∈ R' | x ∉ E⟫
  have trees := actual_all_trace_sets_have_trees C count pc real top tr big v reals.1
  obtain ⟨a,ao,at'⟩ := trees E sub
  obtain ⟨b,bo,bt⟩ := trees F (fun x xf=>((neg x).mp xf).1)
  exact common_tree_above_moves W reals th gη ⟨sub,F,a,b,neg,ao,at',bo,bt⟩

#print axioms actual_all_trace_sets_have_trees
#print axioms actual_common_two_signed_trees
end UltimateL.RouteOrdGame
