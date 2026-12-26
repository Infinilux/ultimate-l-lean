import UBPointedProductGeneric
import RecoveryRouteColSolovayFull
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N E : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 2500000

include ZE in
/-- Actual two mutually generic factor descent over the inner
pointed-tree poset. Each factor's witness is supplied in its own
true quotient extension with aligned old check values. -/
theorem vp_two_generic_descent (j : FullMap N M) (e : FullMap M E)
    {Q0 L0 X : N.Domain} {Q L C V A : M.Domain} {H : E.Domain}
    (qeq : j.map Q0=Q)
    (ord : ∀ t u,N.mem t Q0 → N.mem u Q0 →
      (Rd_entry_d t u L0 ↔ Rd_entry_d (j.map t) (j.map u) L))
    (qo : Cond_order_d N Q0 L0 Q0)
    (bigQ : Cond_order_d M Q L Q)
    (prod : Prod_d Z Q L Q L C V)
    (hsub : E.MemberSubset H (e.map C))
    (gen : Generic_d M C V C (fun s=>E.mem (e.map s) H))
    (asub : M.MemberSubset A (j.map X))
    (one : ∀ G : E.Domain,E.MemberSubset G (e.map Q) →
      Generic_d M Q L Q (fun t=>E.mem (e.map t) G) →
      let G0 := fun t : N.Domain => E.mem (e.map (j.map t)) G
      let V0 := extension_l N W Q0 L0 Q0 G0
      ∃ (b : N.Domain) (h : FullMap V0 E) (u : V0.Domain),N.mem b Q0 ∧
        (∀ x s y,Check_d N b x s → Qval_d N Q0 L0 Q0 G0 s y → h.map y=e.map (j.map x)) ∧
        h.map u=e.map A) :
    ∃ a0 : N.Domain,j.map a0=A := by
  obtain ⟨G1,G2,g1sub,g2sub,g1,g2,both⟩ := vp_actual_product_factors Z ZE e bigQ prod hsub gen
  let G1' := fun t : N.Domain=>E.mem (e.map (j.map t)) G1
  let G2' := fun t : N.Domain=>E.mem (e.map (j.map t)) G2
  have g1' : Generic_d N Q0 L0 Q0 G1' := vp_generic_reflect Z W j qeq ord g1
  have g2' : Generic_d N Q0 L0 Q0 G2' := vp_generic_reflect Z W j qeq ord g2
  obtain ⟨C0,V0,prod0,po0⟩ := product_order_l W qo qo
  obtain ⟨ceq,cv⟩ := vp_product_poset_image Z W j qeq ord prod0 prod
  have localProd := vp_generic_reflect Z W j ceq cv gen
  have predEq :
      (fun s : N.Domain=>E.mem (e.map (j.map s)) H) =
        (fun s : N.Domain=>∃ p q,G1' p ∧ G2' q ∧ KPair_d N s p q) := by
    funext s
    apply propext
    constructor
    · intro hs
      obtain ⟨p,q,pg,qg,sp⟩ := (both (j.map s)).mp hs
      obtain ⟨p0,p0q,ep⟩ := (j.full Q0 p).mp (qeq.symm ▸ (g1.proper p pg).1)
      obtain ⟨q0,q0q,eq⟩ := (j.full Q0 q).mp (qeq.symm ▸ (g2.proper q qg).1)
      subst p
      subst q
      obtain ⟨c0,cp⟩ := I.total p0 q0
      have cs := j.inj (kpair_unique_l M Z.1 (image_kpair_l j.map j.full cp) sp)
      exact ⟨p0,q0,pg,qg,cs ▸ cp⟩
    · rintro ⟨p,q,pg,qg,sp⟩
      exact (both (j.map s)).mpr ⟨j.map p,j.map q,pg,qg,image_kpair_l j.map j.full sp⟩
  have pairgen : Generic_d N C0 V0 C0 (fun s=>∃ p q,G1' p ∧ G2' q ∧ KPair_d N s p q) :=
    predEq ▸ localProd
  obtain ⟨b,h,u,bq,align,ha⟩ := one G1 g1sub g1
  obtain ⟨c,h',u',cq,align',ha'⟩ := one G2 g2sub g2
  let ej : FullMap N E := j.composed e
  have same : h.map u=h'.map u' := ha.trans ha'.symm
  have sub : E.MemberSubset (h.map u) (ej.map X) := by
    rw [ha]
    exact (image_subset_iff_l e.map e.inj e.full).mpr asub
  obtain ⟨a0,eq⟩ := actual_mutually_generic_subset_descends W ZE qo qo prod0 g1' g2' pairgen bq cq
    ej h h' align align' same sub
  exact ⟨a0,e.inj (eq.trans ha)⟩

#print axioms vp_two_generic_descent
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
