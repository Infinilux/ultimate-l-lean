import UltimateL_WoodinHODMeasureFamily
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! The large section of a given homogeneous tree is the same actual
set when rebuilt inside HOD on an internal finite word. Hence the
source tree's concentration on that section survives the HOD trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z in
/-- Exact tree-section concentration in both directions, with no new
genericity or branch-existence assumption. The ambient ultrafilter
need not be an HOD set; only its traced row is in HOD. -/
theorem hod_tag_concentration_trace {n p Q X T s V : H.Domain} {U : M.Domain}
    (fs : H.IsSetRelation I s) (words : Rq_words_d n p X)
    (trace : MeasureHODTrace_d U V.val) :
    (∃ E, M.mem E U ∧ Td_tag_section_d n.val Q.val X.val T.val s.val E) ↔
      ∃ E : H.Domain, H.mem E V ∧ Td_tag_section_d n Q X T s E := by
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨E,sec⟩ := rq_tag_section_l W n Q X T s
  have up := rq_tag_section_image_l W Z e.map e.inj e.full fs words sec
  constructor
  · rintro ⟨E',large,sec'⟩
    have eq := Z.1.eq_of_same_members E' E.val (fun x => (sec' x).trans (up x).symm)
    exact ⟨E,(trace E.val).mpr ⟨eq ▸ large,E.property⟩,sec⟩
  · rintro ⟨E',large,sec'⟩
    exact ⟨E'.val,((trace E'.val).mp large).1,
      rq_tag_section_image_l W Z e.map e.inj e.full fs words sec'⟩

#print axioms hod_tag_concentration_trace
end UltimateL.Intro.RankMarker
