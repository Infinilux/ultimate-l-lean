import ColumnConePowerCover
import ColumnInaccessible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W : Structure.{0}} (AC : W.Models ZFC)
local_alias "T" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP T
local_alias "I" => kp_pair_l K

include AC in
theorem first_omega_exists {w : W.Domain} (hw : W.IsOmega w) :
    ∃ b,W.IsCardinalSuccessor I b w := by
  obtain ⟨b,hb⟩ := ZF.exists_hartogsNumber T I w
  have wo := hw.isOrdinal K
  have wb := (hb.2 w wo).mpr (ZF.exists_inclusionInjection T I (fun _ h=>h))
  refine ⟨b,hb.isCardinal T I,wb,?_⟩
  intro a ac wa
  rcases KP.ordinal_trichotomy_l K hb.1 ac.1 with eq|ba|ab
  · exact .inl eq
  · exact .inr ba
  · have ct := (hb.2 a ac.1).mp ab
    exact (ac.2 w wa (ZF.equinumerous_of_cardinalLessOrEqual T I
      (ZF.exists_inclusionInjection T I (ac.1.transitive w wa)) ct)).elim

set_predicate OrdinalCodeValue / ordinalCodeValue_m (w o f g κ r a) in W :=
  ⟪(a ∈ κ ∧ HCDecoded(w,o,f,g,r,a)) ∨
    ((∀ y ∈ κ,¬ HCDecoded(w,o,f,g,r,y)) ∧ a=o)⟫
include AC in
theorem first_omega_reals_surj {w R κ : W.Domain} (real : Baire_d I w R)
    (first : W.IsCardinalSuccessor I κ w) :
    ∃ F,W.IsSetFunctionFromTo I F R κ ∧ W.IsSetSurjectiveOnto I F R κ := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have ok := first.1.1.transitive w first.2.1 o ow
  obtain ⟨f,g,idx⟩ := kc_index_exists_l T real.1
  obtainₛ (point) F,ff,fr := ⟪r ∈ R ↦ a ∈ κ | a ∈ κ ∧ OrdinalCodeValue(w,o,f,g,κ,r,a)⟫ using I
  case total =>
    intro r rr
    by_cases hit : ∃ a,W.mem a κ ∧ HCDecoded (M:=W) w o f g r a
    · obtain ⟨a,ak,code⟩ := hit
      exact ⟨a,ak,.inl ⟨ak,code⟩⟩
    · exact ⟨o,ok,.inr ⟨fun a ak code=>hit ⟨a,ak,code⟩,fun _=>Iff.rfl⟩⟩
  case unique =>
    intro r rr a b ⟨ak,ar⟩ ⟨bk,br⟩
    rcases ar with ⟨_,ac⟩|⟨no,ae⟩
    · rcases br with ⟨_,bc⟩|⟨no,_⟩
      · exact hc_decode_unique T real.1 idx (fn0_of_function_l K ((real.2 r).mp rr)) ac bc
      · exact (no a ak ac).elim
    · rcases br with ⟨_,bc⟩|⟨_,be⟩
      · exact (no b bk bc).elim
      · exact T.1.eq_of_same_members a b (fun n=>(ae n).trans (be n).symm)
  refine ⟨F,ff,?_⟩
  intro a ak
  obtain ⟨D,h,cover⟩ := ordinal_countable_hc AC real.1 (first.1.1.mem ak)
    (below_first_omega_countable T real.1 first ak)
  obtain ⟨b,S,F',bb,bc⟩ := kc_object_encode_l T real.1 ow idx cover
  have br := (real.2 b).mpr (fn0_function_l K bb.1)
  exact ⟨b,br,(fr b a).mpr ⟨br,ak,.inl ⟨ak,S,D,F',bc⟩⟩⟩

variable {M : Structure.{0}} (Z : M.Models ZF) (e : FullMap W M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
include AC Z in
theorem first_omega_countable_in_ad {w R : M.Domain} {v κ : W.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (hv : W.IsOmega v) (first : W.IsCardinalSuccessor I κ v) :
    M.CardinalLessOrEqual J (e.map κ) w := by
  obtain ⟨B,br⟩ := baire_exists_l I T hv
  obtain ⟨F,ff,fo⟩ := first_omega_reals_surj AC br first
  obtain ⟨g,gf,go⟩ := ground_reals_enum Z AC e real ad dc br
  have fe := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full ff
  have feo : M.IsSetSurjectiveOnto J (e.map F) (e.map B) (e.map κ) := by
    intro a ak
    obtain ⟨a',a'k,rfl⟩ := (e.full κ a).mp ak
    obtain ⟨b,bB,ba⟩ := fo a' a'k
    exact ⟨e.map b,e.mem.mpr bB,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 ..).mp ba⟩
  obtain ⟨H,hf,hr⟩ := ZF.fseq_compose_l J Z fe gf
  have ho : M.IsSetSurjectiveOnto J H w (e.map κ) := by
    intro a ak
    obtain ⟨b,bB,ba⟩ := feo a ak
    obtain ⟨i,iw,ib⟩ := go b bB
    exact ⟨i,iw,(hr.2 i a).mpr ⟨b,ib,ba⟩⟩
  obtain ⟨k,ki,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal (ZF.modelsKP Z)) hf ho
  exact ⟨k,ki⟩

#print axioms first_omega_exists
#print axioms first_omega_countable_in_ad
end UltimateL.RouteCol
