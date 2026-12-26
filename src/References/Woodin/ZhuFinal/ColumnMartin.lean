import ColumnFixedCapsule
import UltimateL_WoodinGHMartinTwoSuslin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem exact_fixed_presented_from_positive_capsule {w R θ x f g H : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (idx : Kc_index_d I w f g) (th : Theta I R θ)
    (marked : GhMarkedCapsule (M:=M) H R x f g)
    (carrier : GhPositiveCarrier Z w R f g H) :
    ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhTwoSuslin Z w R E ∧
      GhPresented Z w R θ E ∧ GhRawHom Z w θ E := by
  have nonempty := (real.2 f).mpr (fn0_function_l K idx.fst)
  obtain ⟨E,pass,two⟩ := exact_fixed_scs_from_positive_capsule Z real
    (gh_choice_of_dc Z real.1 ⟨f,nonempty⟩ dc) idx th marked carrier
  exact ⟨E,pass,two,gh_martin_two_suslin Z real ad dc th two⟩

theorem fixed_presented_of_bounded_positive_reflection {w R θ x f g : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (idx : Kc_index_d I w f g) (th : Theta I R θ)
    (reflects : GhBoundedCarrierReflection Z w R x f g)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhTwoSuslin Z w R E ∧
      GhPresented Z w R θ E ∧ GhRawHom Z w θ E := by
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  let p : Formula 1 5 := ghMarkedCapsule_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have rd H : Formula.satisfies (env.push H) p ↔ GhMarkedCapsule (M:=M) H R x f g :=
    ghMarkedCapsule_sat_l Z (env.push H) .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have ex : ∃ H, Formula.satisfies (env.push H) p := by
    obtain ⟨E,er,pass⟩ := start
    obtainₛ N,nr := ⟪a ∈ R | a ∉ E⟫
    obtainₛ H,two := ⟪{E,N}⟫
    exact ⟨H,(rd H).mpr ⟨E,(two E).mpr (.inl rfl),N,(two N).mpr (.inr rfl),er,
      (fun a an => ((nr a).mp an).1),(fun a ar => (nr a).trans (and_iff_right ar)),pass⟩⟩
  obtain ⟨H,hp,car⟩ := reflects p (ghMarkedCapsule_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (gh_marked_capsule_bounded ..) ex
  exact exact_fixed_presented_from_positive_capsule Z real ad dc idx th ((rd H).mp hp) car
#print axioms exact_fixed_presented_from_positive_capsule
#print axioms fixed_presented_of_bounded_positive_reflection
end UltimateL.RouteCol
