import UltimateL_WoodinGHLarsonFirstExtensionFactor
import YesMetaZFC.Model.Forcing.Boolean.PrincipalGraph

/-! # A common ambient realisation recovers the original generic

The small quotient filter, as a literal ambient set, is the trace of the
large generic on the accepted principal cone. Every intermediate full ZF
model containing this trace and the old ordering recovers the original
filter by taking its upward closure. No isomorphism fixing only a ground
is used to infer that it fixes a particular new real. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
open UltimateL.Sealing
variable {M N P : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (V : P.Models ZF)
variable (e : FullMap N M) (k : FullMap P M)

include Z W V in
theorem recover_cone {B R z p C : N.Domain} {G A : M.Domain}
    (gen : Generic_d N B R z (fun q => M.mem (e.map q) G))
    (bounded : M.MemberSubset G (e.map B)) (hp : M.mem (e.map p) G) (cone : Rpr_d B R z p C)
    (trace : ∀ a, M.mem a A ↔ M.mem a G ∧ M.mem a (e.map C))
    (kb : ∃ a, k.map a=e.map B) (kr : ∃ a, k.map a=e.map R) (ka : ∃ a, k.map a=A) :
    ∃ f, k.map f=G := by
  obtain ⟨b,eb⟩ := kb
  obtain ⟨s,es⟩ := kr
  obtain ⟨d,ed⟩ := ka
  let I := kp_pair_l (ZF.modelsKP V)
  obtainₛ f,read := ⟪q ∈ b | ∃ t ∈ d, rd_entry0_sat_l(t,q,s)⟫ using I
  have oldEnt := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have newEnt := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  refine ⟨f,Z.1.eq_of_same_members _ _ fun q => ⟨?_,?_⟩⟩
  · intro qf
    obtain ⟨a,af,rfl⟩ := (k.full f q).mp qf
    obtain ⟨ab,t,td,ta⟩ := (read a).mp af
    have tA : M.mem (k.map t) A := ed ▸ k.mem.mpr td
    obtain ⟨r,_,er⟩ := (e.full C _).mp ((trace _).mp tA).2
    obtain ⟨v,vB,ev⟩ := (e.full B _).mp (eb ▸ k.mem.mpr ab)
    have rv := (newEnt _ _ _).mp ta
    rw [← er,← ev,es] at rv
    exact ev ▸ gen.upward r v (er.symm ▸ ((trace _).mp tA).1) vB ((oldEnt _ _ _).mpr rv)
  · intro qG
    obtain ⟨v,vB,rfl⟩ := (e.full B _).mp (bounded _ qG)
    obtain ⟨a,ab,ea⟩ := (k.full b _).mp (eb.symm ▸ e.mem.mpr vB)
    obtain ⟨r,rG,rv,rp⟩ := gen.directed v p qG hp
    have rb := gen.proper r rG
    have rc := cone.1.2.1 p r (cone.1.1 p cone.2.1).1 ⟨rb.1,rb.2,rp⟩ cone.2.1
    have rA := (trace (e.map r)).mpr ⟨rG,e.mem.mpr rc⟩
    obtain ⟨t,td,et⟩ := (k.full d _).mp (ed.symm ▸ rA)
    have native := (oldEnt _ _ _).mp rv
    rw [← et,← ea,← es] at native
    exact (k.full f _).mpr ⟨a,(read a).mpr ⟨ab,t,td,(newEnt _ _ _).mpr native⟩,ea⟩

#print axioms recover_cone
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
