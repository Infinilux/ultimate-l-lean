import ColumnZhuFixedFirstCoherent
import UBDerivedBirthProductABI
import YesMetaZFC.Model.Forcing.Collapse.ProductStepCoherence

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree.Vopenka
variable {N : Structure.{0}} (NZ : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
set_option maxHeartbeats 3500000

/-- A genuine joint product with known first prefix recovers the
specific original bad filter as its first factor. The second generic
is over the actual original extension by that bad filter. -/
theorem zhu_fixed_joint_factor
    {P R Q T J U C S A B b : N.Domain}
    (prod : Prod_d NZ Q T P R J U) (O : Cond_order_d N Q T Q)
    (L : Cond_order_d N P R P) (OJ : Cond_order_d N J U J)
    (hb : N.mem b Q) (top : ∀ q,N.mem q Q→Entry_d N q b T)
    (_small : Prod_d NZ Q T C S A B)
    {F F₁ G K₁ : N.Domain→Prop}
    (gen : Generic_d N J U J F) (bad : Generic_d N Q T Q G)
    (first : (fun p=>N.mem p A∧F p)=F₁)
    (rows : ∀ c,F₁ c↔∃ p s,KPair_d N c p s∧G p∧K₁ s)
    (inh : ∃ s,N.mem s C∧K₁ s) :
    let E := extension_l N NZ Q T Q G
    let _EZ := preserves_zf_l O NZ bad
    ∃ j : FullMap N E, (∀ a t,Check_d N b a t→Qval_d N Q T Q G t (j.map a))∧G b∧
      ∃ K : E.Domain→Prop,Generic_d E (j.map P) (j.map R) (j.map P) K∧
      F=Prod_generic_d NZ J j.map K := by
  dsimp only
  obtain ⟨g,gg,j,checks,gb,V,K,ord,genK,read,filter,iso⟩ :=
    vp_birth_actual_product_factor NZ prod O L OJ hb top gen
  have sub p (pg : G p) : g p := by
    obtain ⟨s,sC,sK⟩ := inh
    obtain ⟨c,cp⟩ := I.total p s
    have f1 := (rows c).mpr ⟨p,s,cp,pg,sK⟩
    have fc := ((congrFun first c).mpr f1).2
    obtain ⟨_,q,t,ct,qg,tK⟩ := (filter c).mp fc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N cp ct
    exact qg
  have eq : g=G := by
    funext p
    apply propext
    refine ⟨fun pg=>?_,sub p⟩
    apply (bad.mem_iff_compatible_l NZ O (gg.proper p pg).1).mpr
    intro q qG
    obtain ⟨r,rg,rq,rp⟩ := gg.directed q p (sub q qG) pg
    exact ⟨r,⟨(gg.proper r rg).1,(gg.proper r rg).2,rq⟩,rp⟩
  subst g
  exact ⟨j,checks,gb,K,(generic_order_l read K).mpr genK,
    funext fun v=>propext (filter v)⟩

#print axioms zhu_fixed_joint_factor
end UltimateL.RouteCol
