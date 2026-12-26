import UltimateL_WoodinGHLocalNameStorage

/-! All Jensen values of the original ready carrier provide the bounded
certificate of a chosen stage over any retained set W, independently
of the original seed of the carrier itself. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)

include Z in
set_option maxHeartbeats 350000 in
theorem gh_sliding_native_enclosure {S U W α : M.Domain} (tu : M.TransitiveSet U)
    (sU : M.mem S U) (ready : GhReadyAt (M := M) S U sU)
    (wU : M.mem W U) (αU : M.mem α U) (oα : M.IsOrdinal α) :
    ∃ D A F C₀, M.mem D U ∧ M.mem A U ∧ M.mem F U ∧ M.mem C₀ U ∧
      Ja_d W α D ∧ Rc_cert_d ja_op_s (ja_env_l W) A F C₀ ∧ M.mem α A ∧ Rd_entry_d α D F := by
  let ne : Nonempty {x // M.mem x U} := ⟨⟨S,sU⟩⟩
  let N := rt_model_l U ne
  let w : N.Domain := ⟨W,wU⟩
  let a : N.Domain := ⟨α,αU⟩
  have ext := rt_model_ext_l Z.1 tu ne
  obtain ⟨d,hd⟩ := ready.2.1.2 w a ((gh_club_ord_abs Z tu ne a).mpr oα)
  let i : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun x y =>
    ⟨fun h => ⟨⟨y,tu x.val x.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩
  have cup := Relative.ja_value_image_l i.map i.inj i.full hd
  change Relative.Ja_value_d W α d.val at cup
  obtain ⟨C₀,A,F,cert,hA,edge⟩ := (rc_value_sat_l ext ja_op_s (ja_env_l w) a d).mp hd
  let ρ : Env N 4 := ⟨fun j => [w,A,F,C₀].get j,fun _ => w⟩
  have sat := (ja_cert_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr cert
  have moved := (rt_model_delta_l tu ne (ja_cert_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp sat
  have certM := (ja_cert_sat_l Z.1 (image_env_l Subtype.val ρ)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp moved
  change Rc_cert_d ja_op_s (ja_env_l W) A.val F.val C₀.val at certM
  exact ⟨d.val,A.val,F.val,C₀.val,d.property,A.property,F.property,C₀.property,⟨oα,cup⟩,certM,hA,
    (rt_entry_l tu ne Z.1 a d F).mp edge⟩

#print axioms gh_sliding_native_enclosure
end UltimateL.Intro.RankMarker
