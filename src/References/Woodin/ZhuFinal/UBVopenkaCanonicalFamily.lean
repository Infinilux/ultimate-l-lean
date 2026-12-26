import UBVopenkaIndexOutput
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

set_predicate VpExactDense / vpExactDense_m (S C L z F) in M using Z.1 :=
  ⟪∀ D,D ∈ F ↔ Ha_d[false] (S,D) ∧ dense_set_sat_l(C,L,z,D)⟫

theorem vp_dense_absolute {C L z D : (N).Domain} :
    Dense_set_d N C L z D ↔ Dense_set_d M C.val L.val z.val D.val := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  refine ⟨fun h => image_global_dense_l W Z.1 e.map e.inj e.full h,?_⟩
  intro h
  refine ⟨fun p hp => ⟨(h.1 p.val hp).1,fun eq => (h.1 p.val hp).2
    (congrArg (fun a : (N).Domain => a.val) eq)⟩,?_⟩
  intro p pc nz
  obtain ⟨q,qq,qD⟩ := h.2 p.val pc (fun eq => nz (Subtype.ext eq))
  let q' : (N).Domain := ⟨q,ha_trans_l C.property qq.1⟩
  exact ⟨q',⟨qq.1,fun eq => qq.2.1 (congrArg (fun a : (N).Domain => a.val) eq),
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 q' p L).mpr qq.2.2⟩,qD⟩

theorem vp_exact_dense_family {C L z F : (N).Domain}
    (family : ∀ D,(N).mem D F ↔ Dense_set_d N C L z D) :
    VpExactDense S C.val L.val z.val F.val := by
  intro D
  constructor
  · intro h
    let D' : (N).Domain := ⟨D,ha_trans_l F.property h⟩
    exact ⟨D'.property,(vp_dense_absolute Z S).mp ((family D').mp h)⟩
  · rintro ⟨hh,dense⟩
    exact (family ⟨D,hh⟩).mpr ((vp_dense_absolute Z S).mpr dense)

include Z in
theorem vp_exact_dense_unique {C L z F F' : M.Domain}
    (d : VpExactDense S C L z F) (e : VpExactDense S C L z F') : F=F' :=
  Z.1.eq_of_same_members _ _ fun D => (d D).trans (e D).symm

#print axioms vp_exact_dense_family
end UltimateL.HODSeat.RelativeDegree.Vopenka
