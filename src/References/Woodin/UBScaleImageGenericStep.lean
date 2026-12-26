import UBScaleFilteredDense
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Order.GenericHullCollapse
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}} (Z : M.Models ZF) (WN : N.Models ZF)
    (e : CheckedMap M N)
variable {Q T X : M.Domain} {H : N.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M Q T Q) (gen : Generic_d M Q T Q G)
    (tr : M.TransitiveSet X) (qX : M.mem Q X)
    (members : ∀ x, N.mem x H ↔ ∃ p, G p ∧ e.map p=x)

include Z WN O gen tr qX members in
theorem image_generic_step_l {p a : N.Domain} (pX : N.mem p (e.map X)) (aX : N.mem a (e.map X))
    (pH : N.mem p H) :
    ∃ q, N.mem q (e.map X) ∧ Gh_step_d (e.map Q) (e.map T) H p a q := by
  obtain ⟨p₀,gp,rfl⟩ := (members p).mp pH
  obtain ⟨a₀,a₀X,rfl⟩ := (e.full X a).mp aX
  have eqMem : G a₀ ↔ N.mem (e.map a₀) H :=
    ⟨fun h=>(members _).mpr ⟨a₀,h,rfl⟩,fun h=>by
      obtain ⟨a,ha,eq⟩ := (members _).mp h
      exact (e.inj eq) ▸ ha⟩
  have start : ∃ r, G r ∧ Entry_d M r p₀ T ∧ (G a₀ → Entry_d M r a₀ T) := by
    rcases Classical.em (G a₀) with ha | no
    · obtain ⟨r,hr,rp,ra⟩ := gen.directed p₀ a₀ gp ha
      exact ⟨r,hr,rp,fun _=>ra⟩
    · exact ⟨p₀,gp,O.refl p₀ (gen.proper p₀ gp).1,fun ha=>(no ha).elim⟩
  obtain ⟨r,gr,rp,ra⟩ := start
  have memX q (hq : G q) : N.mem (e.map q) (e.map X) :=
    (image_member_l e.map e.inj e.full).mpr (tr Q qX q (gen.proper q hq).1)
  have ent p q : Entry_d M p q T ↔ Entry_d N (e.map p) (e.map q) (e.map T) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) WN.1 p q T
  rcases Classical.em (Dense_set_d N (e.map Q) (e.map T) (e.map Q) (e.map a₀)) with dense | no
  · have dense' := global_dense_reflect Z WN e dense
    obtain ⟨q,gq,qa,qr⟩ := gen.meets_below_l Z O gr (fun s hs=>dense'.2 s hs.1 hs.2.1)
    have qp := O.trans q r p₀ (gen.proper q gq).1 (gen.proper r gr).1 (gen.proper p₀ gp).1 qr rp
    refine ⟨e.map q,memX q gq,(members _).mpr ⟨q,gq,rfl⟩,(ent q p₀).mp qp,?_,?_⟩
    · intro ah
      have ga := eqMem.mpr ah
      exact (ent q a₀).mp (O.trans q r a₀ (gen.proper q gq).1 (gen.proper r gr).1 (gen.proper a₀ ga).1 qr (ra ga))
    · exact fun _ => (image_member_l e.map e.inj e.full).mpr qa
  · exact ⟨e.map r,memX r gr,(members _).mpr ⟨r,gr,rfl⟩,(ent r p₀).mp rp,
      fun ah=>(ent r a₀).mp (ra (eqMem.mpr ah)),fun h=>(no h).elim⟩

#print axioms image_generic_step_l
end UltimateL.HODSeat.UBScaleSource
