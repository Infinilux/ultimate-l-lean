import UBDerivedFixedPrefixCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000
include ZW in
theorem vp_generic_cone {P U z : W.Domain} {H : W.Domain → Prop}
    (O : Cond_order_d W P U z) (g : Generic_d W P U z H)
    {b : W.Domain} (hb : H b) :
    ∃ Q S, W.MemberSubset Q P ∧
      ∃ _L : Cond_order_d W Q S Q,
      ∃ K : W.Domain → Prop, Generic_d W Q S Q K ∧ K b ∧
        (∀ q, W.mem q Q → Entry_d W q b S) ∧
        Miso_over_d (extension_l W ZW Q S Q K) (extension_l W ZW P U z H)
          (Gval_d W Q S Q K) (Gval_d W P U z H) := by
  have hZF := ZW
  have ext := ZW.1
  obtainₛ Q, hQ := ⟪q ∈ P | Below_d(P,U,z,q,b)⟫
  have cone q : W.mem q Q ↔ Below_d W P U z q b :=
    (hQ q).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have sub : W.MemberSubset Q P := fun q hq => ((cone q).mp hq).1
  have nz q (hq : W.mem q Q) : q ≠ Q :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP ZW) Q (eq ▸ hq)
  obtainₛ S,_rel,hS := ⟪q, r ∈ Q | entry_sat_l(q,r,U)⟫ using J
  have L : Cond_order_d W Q S Q := ⟨
    fun q hq => (hS q q).mpr ⟨hq,hq,O.refl q (sub q hq)⟩,
    fun a d e ha hd he ad de => (hS a e).mpr ⟨ha,he,
      O.trans a d e (sub a ha) (sub d hd) (sub e he)
        ((hS a d).mp ad).2.2 ((hS d e).mp de).2.2⟩,
    fun q _ qQ => (nz Q ((hS q Q).mp qQ).2.1 rfl).elim⟩
  have OC : Cond_order_d W Q U z := ⟨fun q hq => O.refl q (sub q hq),
    fun a d e ha hd he ad de => O.trans a d e (sub a ha) (sub d hd) (sub e he) ad de,
    fun q hq => O.zero q (sub q hq)⟩
  obtainₛ F,_rel,hF := ⟪q, r ∈ Q | q = r⟫ using J
  have eq {q r} (qr : Entry_d W q r F) : q = r := ((hF q r).mp qr).2.2
  have hqF q (hq : W.mem q Q) : Entry_d W q q F := (hF q q).mpr ⟨hq,hq,rfl⟩
  have functional q r s (qr : Entry_d W q r F) (qs : Entry_d W q s F) : r = s := (eq qr).symm.trans (eq qs)
  have map : Dmap_d Q S Q Q U z F := dmap_of_order_l OC
    (fun q hq _ => ⟨q,hqF q hq⟩)
    (fun q r qr => ⟨⟨((hF q r).mp qr).1,nz q ((hF q r).mp qr).1⟩,
      ((hF q r).mp qr).2.1,((cone r).mp ((hF q r).mp qr).2.1).2.1⟩) functional
    (fun p q x y px qy => (eq px) ▸ (eq qy) ▸
      ((hS p q).trans ⟨fun h => h.2.2,fun h => ⟨((hF p x).mp px).1,((hF q y).mp qy).1,h⟩⟩).symm)
    (fun x hx _ => ⟨x,x,hqF x hx,OC.refl x hx⟩)
  let reg := map.cone_regular_l O (g.proper b hb).1 cone
  have dense q (hq : Below_d W P U z q b) : ∃ p r, Entry_d W p r F ∧ Entry_d W r q U :=
    ⟨q,q,hqF q ((cone q).mpr hq),O.refl q hq.1⟩
  have bQ := (cone b).mpr (below_refl_l O (g.proper b hb).1 (g.proper b hb).2)
  let K := Pull_generic_d W F H
  have hKb : K b := ⟨b,hqF b bQ,hb⟩
  have k := reg_generic_l L O ZW reg g ⟨b,hKb⟩
  exact ⟨Q,S,sub,L,K,k,hKb,fun q hq => (hS _ _).mpr ⟨hq,bQ,((cone q).mp hq).2.2⟩,
    reg.dense_ground_l ZW L O functional g hb dense⟩

#print axioms vp_generic_cone
end UltimateL.HODSeat.RelativeDegree.Vopenka
