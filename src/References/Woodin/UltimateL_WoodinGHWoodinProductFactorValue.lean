import UltimateL_WoodinGHWoodinProductFactorName
import UltimateL_WoodinGHWoodinProductFactorBasis

/-! # The small quotient over the specified actual intermediate filter

Combine the original large-extension name with the arbitrary Boolean
quotient, and identify its first-stage filter pointwise with the given
one. This moves the quotient into the stipulated extension, not merely
some extension by an unspecified generic on the same ordering. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal BooleanZF
open UltimateL.Sealing
variable {M N : Structure.{0}} (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
variable (e : FullMap N M) {B R z Q S v κ : N.Domain} {G : N.Domain → Prop} {F : M.Domain}
local_alias "E" => extension_l N W B R z G
local_alias "G₀" => fun q => M.mem (e.map q) F
local_alias "E₀" => extension_l N W Q S v G₀

theorem factored_value (ba : Boolean_d I B R z) (T : Cond_order_d N Q S v)
    (gen : Generic_d N B R z G) (sm : Generic_d N Q S v G₀)
    (bounded : M.MemberSubset F (e.map Q)) (j : FullMap E M)
    (fixed : ∀ a y, Gval_d N B R z G a y → j.map y=e.map a) (present : ∃ y, j.map y=F)
    (size : N.CardinalLessOrEqual I B κ) :
    ∃ (p C c : N.Domain) (i : N.Domain → E₀.Domain),
      G p ∧ Rpr_d B R z p C ∧ G₀ c ∧ Function.Injective i ∧
      (∀ a y, E₀.mem y (i a) ↔ ∃ x, N.mem x a ∧ i x=y) ∧
      (∀ a t, Check_d N c a t → Qval_d N Q S v G₀ t (i a)) ∧
      ∃ (Y J : E₀.Domain) (U : E₀.Domain → Prop), Cond_order_d E₀ Y J Y ∧
        E₀.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l T W sm))) Y (i κ) ∧ Generic_d E₀ Y J Y U ∧
        (∀ y, U y ↔ ∃ q, N.mem q C ∧ G q ∧ i q=y) ∧ U (i p) ∧ (∀ y, E₀.mem y Y → Entry_d E₀ y (i p) J) ∧
        Miso_over_d E (extension_l E₀ (preserves_zf_l T W sm) Y J Y U)
          (Gval_d N B R z G) (fun x => Gval_d E₀ Y J Y U (i x)) := by
  have bigOrder := cond_order_l N W.1 (KP.exists_pair K) ba
  obtain ⟨b,p,D,τ,A,S₀,e₀,C,L,V,d,f,_,hp,h,_,read⟩ := factor_name W e bigOrder T gen sm bounded j fixed present
  obtain ⟨H,small,old,c,i,hc,inj,full,checks,rest⟩ := small_factor_basis W ba gen hp h size
  have heq : H=G₀ := funext fun q => propext ((old q).trans (read q).symm)
  subst H
  exact ⟨p,C,c,i,hp,⟨h.cone,h.point,h.minimal⟩,hc,inj,full,checks,rest⟩

#print axioms factored_value
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
