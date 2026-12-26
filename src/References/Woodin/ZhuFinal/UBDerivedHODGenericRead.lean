import UBVopenkaCanonicalFamily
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

/-- Exact global dense formulation of genericity over the literal
HOD submodel. This keeps the ground HOD and eventual generic-extension
HOD separate, with no claim that all their sets agree. -/
theorem hod_generic_read {C L z : (N).Domain} {H : M.Domain}
    (order : Cond_order_d N C L z) :
    (Generic_d N C L z (fun p => M.mem p.val H) ∧ M.MemberSubset H C.val) ↔
      VpFilter C.val L.val z.val H ∧
      ∀ D,Hb_d S D → Dense_set_d M C.val L.val z.val D →
        ∃ q,M.mem q H ∧ M.mem q D := by
  obtain ⟨F,fam⟩ := vp_dense_family_exists Z S (C:=C) (L:=L) (z:=z)
  have ex := vp_exact_dense_family Z S fam
  rw [vp_family_generic Z S order F fam]
  exact and_congr Iff.rfl ⟨fun h D hd dd=>h D ((ex D).mpr ⟨hd,dd⟩),
    fun h D df=>h D ((ex D).mp df).1 ((ex D).mp df).2⟩

theorem hod_order_read {C L z : (N).Domain} :
    Cond_order_d N C L z ↔ Cond_order_d M C.val L.val z.val := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have entry p q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 p q L
  constructor
  · intro ord
    refine ⟨?_,?_,?_⟩
    · intro p pc
      let p' : (N).Domain := ⟨p,ha_trans_l C.property pc⟩
      exact (entry p' p').mp (ord.refl p' pc)
    · intro p q r pc qc rc pq qr
      let p' : (N).Domain := ⟨p,ha_trans_l C.property pc⟩
      let q' : (N).Domain := ⟨q,ha_trans_l C.property qc⟩
      let r' : (N).Domain := ⟨r,ha_trans_l C.property rc⟩
      exact (entry p' r').mp (ord.trans p' q' r' pc qc rc ((entry p' q').mpr pq) ((entry q' r').mpr qr))
    · intro p pc pz
      let p' : (N).Domain := ⟨p,ha_trans_l C.property pc⟩
      exact congrArg Subtype.val (ord.zero p' pc ((entry p' z).mpr pz))
  · intro ord
    exact ⟨fun p pc=>(entry p p).mpr (ord.refl p.val pc),
      fun p q r pc qc rc pq qr=>(entry p r).mpr
        (ord.trans p.val q.val r.val pc qc rc ((entry p q).mp pq) ((entry q r).mp qr)),
      fun p pc pz=>Subtype.ext (ord.zero p.val pc ((entry p z).mp pz))⟩

#print axioms hod_generic_read
#print axioms hod_order_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
