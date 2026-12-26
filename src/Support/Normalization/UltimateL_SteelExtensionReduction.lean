import UltimateL_SteelOldSupport
import UltimateL_TdMeasuredPresentation

/-! Eliminate support normalization and the restriction to checked bounds
from the countable-tower representation problem. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem Represents.of_index_injection {w R A T U f : M.Domain}
    (rep : Represents (M := M) w R A T)
    (inj : M.IsSetInjectionFromTo I f U T) :
    Represents (M := M) w R A U := by
  obtain ⟨X,Q,p,S,G,labels,fp,fn,good,proj,test⟩ := rep
  refine ⟨X,Q,p,S,G,labels,fp,fn,?_,proj,test⟩
  intro n μ h
  obtain ⟨u,c⟩ := good n μ h
  exact ⟨u,CompleteOn.of_index_injection Z u.1.2.1 c inj⟩

variable {w : M.Domain}
section Tower
variable (CM : M.Models ZFC)
local_alias "ZG" => ZFC.models_zf_l CM
variable {δ V P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d (pairs CM) δ V)
    (carrier : Ct_carrier_d (pairs CM) w V P)
    (a : CountablePresentation CM order g)
local_alias "D" => extension_l M ZG P U P J
local_alias "e" => a.e.map
local_alias "i" => a.i.map
local_alias "j" => a.j

variable (wd : Woodin_d (pairs CM) δ)

include hw rank carrier wd in
theorem normalized_all_iff_represents_all {A : D.Domain} :
    (∀ T, Normalized CM order g a w R T A) ↔
      ∀ L, Represents (M := D) (i (j w)) (i (j R)) A L := by
  let O := ct_order_l ZG carrier order
  let CD := preserves_zfc_l O CM g
  let ZD := ZFC.models_zf_l CD
  let ID := kp_pair_l (ZF.modelsKP ZD)
  rw [(copy_omega CM order g hw wd rank carrier a).1]
  constructor
  · intro all B
    obtain ⟨β,card,eq⟩ := ZFC.cardinal_rep_l ID CD B
    obtain ⟨α,_,rfl⟩ := every_ordinal_old ZG O g a.e a.ground card.1
    obtain ⟨b,bij⟩ := eq.symm ZD ID
    exact ((normalized_iff_represents CM order g hw rank carrier a).mp
      (all α)).of_index_injection ZD bij.1
  · exact fun all T => (normalized_iff_represents CM order g hw rank carrier a).mpr (all (e T))

include hw rank carrier wd in
/-- Recover one set in the tower from arbitrary extension representations,
even if all their supports, labels and projection maps are new. -/
theorem recover_of_represents {A : D.Domain}
    (sub : D.MemberSubset A (i (j R)))
    (rep : ∀ L, Represents (M := D) (i (j w)) (i (j R)) A L) :
    let N := ft_structure_l ZG order g
    ∃ B, i B = A ∧ N.MemberSubset B (j R) ∧
      ∀ T, Represents (M := N) (j w) (j R) B T :=
  recover_all CM order g hw wd rank carrier a sub (enough CM order g carrier a
    ((normalized_all_iff_represents_all CM order g hw rank carrier a wd).mpr rep))

end Tower

#print axioms normalized_all_iff_represents_all
#print axioms recover_of_represents

/-- In the extension it suffices to build systems for forcing-complemented
trees at internal cardinal bounds. Conversely each such bound is covered
by ExtensionRepresentation. No normalization is required of the systems. -/
theorem extensionRepresentation_iff_tree_cardinals :
    ExtensionRepresentation.{u} ↔
      ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
        (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
        Baire_d (pairs c.C) c.w R →
        let E := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
        let CE := preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
          c.C s.generic
        ∀ A, E.MemberSubset A (a.i.map (a.j R)) →
          TreeBaire (ZFC.models_zf_l CE) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
          ∀ κ, E.IsCardinal (pairs CE) κ →
            Represents (M := E) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A κ := by
  constructor
  · intro rep c wf s a R real _ _ A sub tree κ _
    let CE := preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
      c.C s.generic
    have re := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
    have ub := (theorem32_exact CE re sub).mpr tree
    exact (normalized_all_iff_represents_all c.C s.order s.generic c.omega s.rank s.carrier
      a c.woodin).mp (rep c wf s a R real A sub ub) κ
  · intro rep c wf s a R real _ A sub ub
    let CE := preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
      c.C s.generic
    let ZE := ZFC.models_zf_l CE
    have re := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
    have tree := (theorem32_exact CE re sub).mp ub
    apply (normalized_all_iff_represents_all c.C s.order s.generic c.omega s.rank s.carrier
      a c.woodin).mpr
    intro B
    obtain ⟨κ,card,eq⟩ := ZFC.cardinal_rep_l (pairs CE) CE B
    obtain ⟨_,bij⟩ := eq.symm ZE (pairs CE)
    exact (rep c wf s a R real A sub tree κ card).of_index_injection ZE bij.1

#print axioms extensionRepresentation_iff_tree_cardinals
end UltimateL.Sealing.Measure
