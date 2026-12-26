import UBPointedInnerTrace
import ColumnProductFactors
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 1800000

include ZE in
/-- Project the true set of product-generic conditions to two actual
sets in the common extension and verify the exact product membership
law (not merely two unrelated generic predicates). -/
theorem vp_actual_product_factors (e : FullMap M E)
    {Q L C V : M.Domain} {H : E.Domain}
    (qo : Cond_order_d M Q L Q)
    (prod : Prod_d Z Q L Q L C V)
    (hsub : E.MemberSubset H (e.map C))
    (gen : Generic_d M C V C (fun s=>E.mem (e.map s) H)) :
    ∃ G1 G2,E.MemberSubset G1 (e.map Q) ∧ E.MemberSubset G2 (e.map Q) ∧
      Generic_d M Q L Q (fun t=>E.mem (e.map t) G1) ∧
      Generic_d M Q L Q (fun t=>E.mem (e.map t) G2) ∧
      (∀ s,E.mem (e.map s) H ↔ ∃ p q,E.mem (e.map p) G1 ∧ E.mem (e.map q) G2 ∧ KPair_d M s p q) := by
  let Q' := e.map Q
  let U := fun s : M.Domain=>E.mem (e.map s) H
  have comp {s p q : M.Domain} (su : U s) (sp : KPair_d M s p q) :
      M.mem p Q ∧ M.mem q Q := Prod_d.components_l Z prod (gen.proper s su).1 sp
  obtainₛ G1,g1 := ⟪p ∈ Q' | ∃ q ∈ Q',∃ s ∈ H,KPair_d(s,p,q)⟫
  obtainₛ G2,g2 := ⟪q ∈ Q' | ∃ p ∈ Q',∃ s ∈ H,KPair_d(s,p,q)⟫
  have left p : E.mem (e.map p) G1 ↔ LeftGeneric U p := by
    constructor
    · rintro pp
      obtain ⟨_,q,qq,s,su,sp⟩ := (g1 _).mp pp
      obtain ⟨q0,q0q,eq⟩ := (e.full Q q).mp qq
      obtain ⟨s0,s0c,es⟩ := (e.full C s).mp (hsub s su)
      subst q
      subst s
      obtain ⟨t,tp⟩ := J.total p q0
      have eq := e.inj (kpair_unique_l E ZE.1 (image_kpair_l e.map e.full tp) sp)
      exact ⟨q0,s0,su,eq ▸ tp⟩
    · rintro ⟨q,s,su,sp⟩
      obtain ⟨pq,qq⟩ := comp su sp
      exact (g1 _).mpr ⟨e.mem.mpr pq,e.map q,e.mem.mpr qq,e.map s,su,image_kpair_l e.map e.full sp⟩
  have right q : E.mem (e.map q) G2 ↔ RightGeneric U q := by
    constructor
    · rintro qq
      obtain ⟨_,p,pq,s,su,sp⟩ := (g2 _).mp qq
      obtain ⟨p0,p0q,ep⟩ := (e.full Q p).mp pq
      obtain ⟨s0,s0c,es⟩ := (e.full C s).mp (hsub s su)
      subst p
      subst s
      obtain ⟨t,tp⟩ := J.total p0 q
      have eq := e.inj (kpair_unique_l E ZE.1 (image_kpair_l e.map e.full tp) sp)
      exact ⟨p0,s0,su,eq ▸ tp⟩
    · rintro ⟨p,s,su,sp⟩
      obtain ⟨pq,qq⟩ := comp su sp
      exact (g2 _).mpr ⟨e.mem.mpr qq,e.map p,e.mem.mpr pq,e.map s,su,image_kpair_l e.map e.full sp⟩
  obtain ⟨one,two,both⟩ := product_generic_factors Z qo qo prod gen
  have eq1 : (fun t=>E.mem (e.map t) G1)=LeftGeneric U := funext fun t=>propext (left t)
  have eq2 : (fun t=>E.mem (e.map t) G2)=RightGeneric U := funext fun t=>propext (right t)
  exact ⟨G1,G2,fun p pg=>((g1 p).mp pg).1,fun p pg=>((g2 p).mp pg).1,
    eq1.symm ▸ one,eq2.symm ▸ two,fun s=>(both s).trans
      (exists_congr fun p=>exists_congr fun q=>and_congr (left p).symm (and_congr_left fun _=>(right q).symm))⟩

#print axioms vp_actual_product_factors
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
