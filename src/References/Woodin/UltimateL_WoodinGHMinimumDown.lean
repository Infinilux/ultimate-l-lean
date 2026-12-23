import UltimateL_WoodinGHContinuous
import UltimateL_WoodinSteelClassification

/-! Continuous functions transfer to a full-real model even if the
ambient wellordering of degrees does not belong to it. Thus no choice
of codes or descent argument there is required for internal minima. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_degree_minimum_down {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) {v r i : L.Domain} {I : M.Domain}
    (real : Baire_d J (e.map v) (e.map r))
    (rv : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (finite : Fseq_space_d J (e.map v) (e.map v) I)
    (fi : Fseq_space_d (kp_pair_l (ZF.modelsKP W)) v v i)
    (mn : GhDegreeMinimum Z (e.map r) I) : GhDegreeMinimum W r i := by
  intro C sub ne
  have sub' : ∀ x, M.mem x (e.map C) → M.MemberSubset x (e.map r) := by
    intro x xc
    obtain ⟨y,h,rfl⟩ := (e.full C x).mp xc
    exact (image_subset_iff_l e.map e.inj e.full).mpr (sub y h)
  obtain ⟨x,xc⟩ := ne
  obtain ⟨A,ac,least⟩ := mn (e.map C) sub' ⟨e.map x,e.mem.mpr xc⟩
  obtain ⟨a,h,rfl⟩ := (e.full C A).mp ac
  refine ⟨a,h,fun b hb => (gh_signed_iff_either_reduces W rv fi (sub a h)).mpr ?_⟩
  rcases (gh_signed_iff_either_reduces Z real finite (sub' _ ac)).mp
    (least (e.map b) (e.mem.mpr hb)) with red|⟨f,cf,flip⟩
  · exact .inl ((reduces_iff_same_reals Z W e rv real).mpr red)
  obtain ⟨g,cg,read⟩ := map_down Z W e rv real cf
  refine .inr ⟨g,cg,fun p hp q hq pq => e.mem.symm.trans ?_⟩
  exact (flip _ (e.mem.mpr hp) _ (e.mem.mpr hq) ((read p hp q hq).mp pq)).trans (not_congr e.mem)

#print axioms gh_degree_minimum_down
end UltimateL.Intro.RankMarker
