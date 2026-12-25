import UltimateL_WoodinIssue30SpanForce
/-!
# Issue 30: countable common-ground comparison at a fixed condition

The order sets, the two powersets and the upper generic are constructed
from the given data. The selected set itself is returned, not just
each of its bits separately.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}} {C : B.Models ZFC} {ZN : N.Models ZF}
  {d : FullMap M N} {e : FullMap B N} {ψ : Rt_form_m 4}
  {w L S R P V : M.Domain} {v T W Q A U : B.Domain}
local_alias "ZB" => ZFC.models_zf_l C
local_alias "τ" => issue30FiniteSchema ψ
local_alias "addr" => issue30AddressSchema τ
local_alias "σ" => issue30PointedSchema τ
local_alias "mark" => issue30MarkSchema
local_alias "virt" => issue30VirtualSchema
local_alias "original" => issue30PositionSchema mark addr
local_alias "target" => issue30PositionSchema virt addr
variable {p x f g X ξ D : M.Domain} {r δ : B.Domain}
  (count : ∃ t : Nat → N.Domain, Function.Surjective t)
variable {x' f' g' Y F : B.Domain}
  (pr : d.map p = e.map r) (place : d.map ξ = e.map δ)
  (xx : d.map x = e.map x') (ff : d.map f = e.map f') (gg : d.map g = e.map g')

include count pr place xx ff gg

set_option maxHeartbeats 1700000 in
theorem issue30_cross_countable (left : Issue30TreeBase Z w L S)
    (right : Issue30TreeBase ZB v T W)
    (real : Baire_d I w R) (actual : Baire_d (kp_pair_l (ZF.modelsKP ZB)) v Q)
    (common : d.map R = e.map Q)
    {J Y : N.Domain} (lift : Issue30LetterLift ZN (d.map w) (d.map S) (e.map W) J Y)
    (psi : Issue30Psi Z σ original p S x f g ξ D) :
    ∃ F, e.map F = d.map D ∧ Issue30Psi ZB σ target r W x' f' g' δ F := by
  have sub := ((issue30_psi_identified Z _ _ psi psi).2.2 w R real).1
  obtain ⟨P,V,w₀,R₀,X,ord,hp,real₀,pow,ox,force⟩ := psi
  obtain rfl := real.1.eq_l Z.1 real₀.1
  obtain rfl := real.2.eq Z.1 real₀.2
  obtain ⟨A,U,other,_⟩ := issue30_pointed_order ZB τ right.1 right.2.1
  have s : Issue30Span Z C ZN d e ψ w L S R P V v T W Q A U :=
    ⟨left,right,real,actual,common,ord,other,J,Y,lift⟩
  have hr : B.mem r A := by
    apply e.mem.mp
    rw [← pr,← (issue30_span_orders s).1]
    exact d.mem.mpr hp
  have od : B.IsOrdinal δ := by
    apply (KP.kp_ord_image_l (ZF.modelsKP ZB) (ZF.modelsKP ZN) e.map e.inj e.full).mpr
    rw [← place]
    exact (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) d.map d.inj d.full).mp ox
  obtain ⟨F,fq,eq⟩ := issue30_span_forward s count force hr pr place sub
  obtainₛ H,power := ⟪𝒫(Q)⟫ using (kp_pair_l (ZF.modelsKP ZB))
  exact ⟨F,eq,A,U,v,Q,H,other,hr,actual,power,od,
    issue30_span_force s count force pr place xx ff gg hr pow power fq eq.symm⟩

#print axioms issue30_cross_countable
end UltimateL.Intro.WeakCollapse
