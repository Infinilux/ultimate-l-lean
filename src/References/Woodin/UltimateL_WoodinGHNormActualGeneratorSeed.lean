import UltimateL_WoodinGHShortCutFamily
import UltimateL_WoodinGHCanonicalTest
import UltimateL_WoodinGHSectionCone
import UltimateL_WoodinRemark44JensenCover
import UltimateL_WoodinGHDegree

/-! Replace the original generator by its actual signed predecessor
pointclass and produce a real surjection onto the entire new seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A real-set generator B need not be the least successful graph.
Its entire signed cone supplies a canonical base for the same ambient model. -/
theorem gh_norm_generator_cone {w R I B S : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I)
    (br : M.MemberSubset B R) (s : Seed (M:=M) B R S)
    (full : ∀ z, La_d S z) :
    ∃ P T, (∀ Y, M.mem Y P ↔ M.MemberSubset Y R ∧ GhSignedReducible Z R I Y B) ∧
      Seed (M:=M) P R T ∧ ∀ z, La_d T z := by
  obtainₛ Q,pow := ⟪𝒫(R)⟫
  obtainₛ P,read := ⟪Y ∈ Q | GhRed_d(R,I,Y,B)⟫
  have law Y : M.mem Y P ↔ M.MemberSubset Y R ∧ GhSignedReducible Z R I Y B :=
    (read Y).trans (and_congr (pow Y) Iff.rfl)
  obtain ⟨T,t⟩ := seed_exists Z P R
  have bb := (gh_signed_iff_either_reduces Z real words br (B:=B)).mpr (.inl (reduces_refl Z real))
  have b := la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z) ((law B).mpr ⟨br,bb⟩)
  exact ⟨P,T,law,t,fun z => gh_real_seed_monotone_param Z t b s (full z)⟩

/-- The signed pointclass and its full Jensen seed, not just the generator or
an individually selected predecessor, have real names. No chart is assumed. -/
theorem gh_norm_actual_generator_seed {w R I B S : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I)
    (br : M.MemberSubset B R) (s : Seed (M:=M) B R S)
    (full : ∀ z, La_d S z) :
    ∃ P T F, (∀ Y, M.mem Y P ↔ M.MemberSubset Y R ∧ GhSignedReducible Z R I Y B) ∧
      Seed (M:=M) P R T ∧ (∀ z, La_d T z) ∧ M.mem R T ∧
      M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T := by
  obtain ⟨P,T,law,base,gen⟩ := gh_norm_generator_cone Z real words br s full
  obtain ⟨C,cf,co⟩ := gh_real_cover_of_cone Z real words (fun Y yp => ((law Y).mp yp).2)
  have bb := (gh_signed_iff_either_reduces Z real words br (B:=B)).mpr (.inl (reduces_refl Z real))
  obtain ⟨F,fn,onto⟩ := family_seed_surjected_by_reals Z real (fun Y yp => ((law Y).mp yp).1)
    ⟨B,(law B).mpr ⟨br,bb⟩⟩ cf co base
  have rt : M.mem R T := by
    obtain ⟨q,qq,tq⟩ := base
    exact tq.1 q tq.2.1 R ((qq R).mpr (.inr rfl))
  exact ⟨P,T,F,law,base,gen,rt,fn,onto⟩

#print axioms gh_norm_actual_generator_seed
end UltimateL.Intro.RankMarker
