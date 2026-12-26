import UBDerivedVopenkaSmall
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

/-- The literal real is actually an element of the full forcing
quotient over HOD. Ground check names are read identically. This is
more than the point filter's meeting condition. -/
theorem vp_hod_read_member {B L z D : (N).Domain} {H x : M.Domain}
    (order : Cond_order_d N B L z)
    (gen : Generic_d N B L z (fun p=>M.mem p.val H))
    (sub : M.MemberSubset H B.val)
    (typed : ∀ p,M.mem p D.val→∃ i k,M.mem i B.val ∧ KPair_d M p i k)
    (read : ∀ k,M.mem k x ↔ ∃ q,M.mem q H∧Rd_entry_d q k D.val) :
    let G := fun p : (N).Domain=>M.mem p.val H
    let E := extension_l N W B L z G
    ∃ j : FullMap E M,(∃ y,j.map y=x) ∧
      ∀ a y,Gval_d N B L z G a y→j.map y=a.val := by
  intro G E
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨b,bH⟩ := gen.inhabited
  obtain ⟨C₀,c₀⟩ := KP.exists_union (ZF.modelsKP W) D
  obtain ⟨C,c⟩ := KP.exists_union (ZF.modelsKP W) C₀
  have type' p (pd : (N).mem p D) : ∃ i k,(N).mem i B∧(N).mem k C∧KPair_d N p i k := by
    obtain ⟨i,k,ib,pair⟩ := typed p.val pd
    obtain ⟨i',k',pair',ei,ek⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full
      (p:=p) pair
    obtain ⟨s,t,ss,tt,pt⟩ := pair'
    have tp := (pt t).mpr (.inr rfl)
    have tc := (c₀ t).mpr ⟨p,pd,tp⟩
    have kc := (c k').mpr ⟨t,tc,(tt k').mpr (.inr rfl)⟩
    exact ⟨i',k',show M.mem i'.val B.val from (show i'.val=i from ei).symm ▸ ib,kc,⟨s,t,ss,tt,pt⟩⟩
  obtain ⟨τ,nt,rows⟩ := weighted_relation_name W (gen.proper b bH).1 type'
  obtain ⟨j,val,ground⟩ := hod_forcing_ground_map Z S order gen sub
  obtain ⟨a,av⟩ := hod_val_total Z S (H:=H) nt
  obtain ⟨y,yv⟩ := name_value_l (R:=L) (z:=z) (U:=G) nt
  have v := weighted_name_actual_value Z S order gen bH rows yv av
  have eq : a=x := Z.1.eq_of_same_members a x fun k=>(v k).trans (read k).symm
  exact ⟨j,⟨y,(val τ y a yv av).trans eq⟩,ground⟩

#print axioms vp_hod_read_member
end UltimateL.HODSeat.RelativeDegree.Vopenka
