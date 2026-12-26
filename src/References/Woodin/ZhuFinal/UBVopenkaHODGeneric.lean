import UBVopenkaPointFilter
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- The ordinal-coded poset actually belongs to HOD[S]; every real x
in A yields a true generic for this very inner model. No genericity
over the whole ambient ZF model is claimed. -/
theorem vp_actual_hod_generic {S A x C L z O : M.Domain}
    (ad : Ob_d S A) (xa : M.mem x A)
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O) :
    let H := hb_model_l Z S
    let _HZ := hb_model_zf_l Z S
    ∃ (C' L' z' : H.Domain),C'.val=C ∧ L'.val=L ∧ z'.val=z ∧
      Cond_order_d H C' L' z' ∧
      Generic_d H C' L' z' (fun q => VpPoint Z S A C x q.val) := by
  intro H HZ
  let I := kp_pair_l (ZF.modelsKP HZ)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let C' : H.Domain := ⟨C,vp_carrier_hod Z ad carrier⟩
  let L' : H.Domain := ⟨L,vp_order_hod Z ad carrier law⟩
  let z' : H.Domain := ⟨z,ha_ordinal_l Z false S (vp_code_ordinal Z bottom)⟩
  have entry (p q : H.Domain) : Entry_d H p q L' ↔ Entry_d M p.val q.val L :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP HZ)) Z.1 p q L'
  have Cmem (q : H.Domain) : H.mem q C' ↔ M.mem q.val C := Iff.rfl
  have lift {q : M.Domain} (qc : M.mem q C) : ∃ p : H.Domain,H.mem p C' ∧ p.val=q :=
    (e.full C' q).mp qc
  have outer := vp_order_valid Z carrier law bottom empty
  have inner : Cond_order_d H C' L' z' := by
    refine ⟨fun q qc => (entry q q).mpr (outer.refl q.val ((Cmem q).mp qc)),?_,?_⟩
    · intro p q r pc qc rc pq qr
      exact (entry p r).mpr (outer.trans p.val q.val r.val pc qc rc ((entry p q).mp pq) ((entry q r).mp qr))
    · intro q qc qz
      exact Subtype.ext (outer.zero q.val qc ((entry q z').mp qz))
  refine ⟨C',L',z',rfl,rfl,rfl,inner,?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q point
    exact ⟨(Cmem q).mpr point.1,fun eq => vp_point_nonbottom Z bottom empty point
      (congrArg (fun a : H.Domain => a.val) eq)⟩
  · obtain ⟨q,point⟩ := vp_point_inhabited Z ad xa carrier
    obtain ⟨q',_,eq⟩ := lift point.1
    exact ⟨q',eq.symm ▸ point⟩
  · intro p q point qc pq
    exact vp_point_upward Z carrier law point ((entry p q).mp pq)
  · intro p q pp qp
    obtain ⟨r,point,rp,rq⟩ := vp_point_directed Z carrier law pp qp
    obtain ⟨r',_,eq⟩ := lift point.1
    exact ⟨r',eq.symm ▸ point,(entry r' p).mpr (eq.symm ▸ rp),(entry r' q).mpr (eq.symm ▸ rq)⟩
  · intro p pp D dense
    have dd := oa_bracket_l.mp (ha_oa_l D.property)
    have ambient : Dense_d M C L z (fun q => M.mem q D.val) p.val := by
      intro q qbelow
      obtain ⟨qc,qnz,qp⟩ := qbelow
      obtain ⟨q',q'C,eq⟩ := lift qc
      have q'nz : q'≠z' := fun h => qnz (eq.symm.trans (congrArg (fun a : H.Domain => a.val) h))
      have q'p : Entry_d H q' p L' := (entry q' p).mpr (eq.symm ▸ qp)
      obtain ⟨r,⟨rc,rnz,rq⟩,rd⟩ := dense q' ⟨q'C,q'nz,q'p⟩
      exact ⟨r.val,⟨rc,fun he => rnz (Subtype.ext he),eq ▸ (entry r q').mp rq⟩,rd⟩
    obtain ⟨q,point,qd⟩ := vp_point_meets_od Z ad carrier law bottom empty pp dd ambient
    obtain ⟨q',_,eq⟩ := lift point.1
    exact ⟨q',eq.symm ▸ point,show M.mem q'.val D.val from eq.symm ▸ qd⟩

#print axioms vp_actual_hod_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka
