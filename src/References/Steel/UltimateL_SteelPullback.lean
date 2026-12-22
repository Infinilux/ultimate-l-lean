import UltimateL_SteelCoded
import UltimateL_WoodinSealing

/-! Range closure for actual countable-tower windows. Countability of a
carrier below is internal to the generic ultrapower, not external countability
of the ground. No external well-foundedness is assumed. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable (c : Context.{u}) (s : Window c)
  (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "N" => ft_structure_l Z s.order s.generic
local_alias "D" => extension_l c.M Z s.P s.U s.P s.J
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l c.C c.omega s.rank
  (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic)
local_alias "ZD" => preserves_zf_l (ct_order_l Z s.carrier s.order) Z s.generic
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

private theorem quotient_reals {R : c.M.Domain} (real : Baire_d (pairs c.C) c.w R) :
    Baire_d IN (a.j c.w) (a.j R) := by
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  let ρ : Env c.M 2 := ⟨fun i => [c.w,R].get i,fun _ => c.w⟩
  exact (baire_sat_l IN ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1)).mp
    ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp
      ((baire_sat_l (pairs c.C) Z.1 ρ (.bound 0) (.bound 1)).mpr real))

/-- Both models use the same real space after applying the collapse.
Fullness at that one set gives the preimage of each function graph. -/
theorem countable_real_cover : RealCover a.i (a.j c.w) := by
  obtain ⟨R,real⟩ := baire_exists_l (pairs c.C) Z c.omega
  have outer := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
  have inner := quotient_reals c s a real
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (a.i.full (a.j R) y).mp
    ((outer.2 y).mpr (fn0_function_l (ZF.modelsKP ZD) hy))
  exact ⟨x,fn0_of_function_l (ZF.modelsKP ZN) ((inner.2 x).mp hx),rfl⟩

/-- All subsets of an internally countable carrier lift, with no
extra real-coverage or choice-of-digits premise. -/
theorem countable_pullback_subset {X : N.Domain}
    (small : N.CardinalLessOrEqual IN X (a.j c.w))
    {S : D.Domain} (sub : D.MemberSubset S (a.i.map X)) : ∃ x, a.i.map x = S := by
  obtain ⟨R,real⟩ := baire_exists_l (pairs c.C) Z c.omega
  have outer := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
  obtain ⟨d,_,hd⟩ := outer.1.1.1
  obtain ⟨e,step,he⟩ := outer.1.1.2 d hd
  have ne : d ≠ e := fun eq => KP.mem_irrefl_d (ZF.modelsKP ZD) e (eq ▸ step.predecessor_mem)
  exact realCover_subset_countable ZN ZD a.i (countable_real_cover c s a) hd he ne X small sub

/-- If the ordinal of labels is the image of a countable ordinal of the
quotient, both outer trees have preimages. The images of the product and
finite-word space are derived here, not included in the assumptions. -/
theorem countable_tree_pair_preimages {h : N.Domain} {Y F T S : D.Domain}
    (small : N.CardinalLessOrEqual IN h (a.j c.w))
    (prod : D.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZD)) Y (a.i.map (a.j c.w)) (a.i.map h))
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP ZD)) (a.i.map (a.j c.w)) Y F)
    (pos : Tree_d (M := D) F T) (neg : Tree_d (M := D) F S) :
    (∃ t, a.i.map t = T) ∧ ∃ t, a.i.map t = S := by
  obtain ⟨R,real⟩ := baire_exists_l (pairs c.C) Z c.omega
  have om := (quotient_reals c s a real).1
  have out := image_omega_kp_l a.i.map a.i.inj a.i.full ZN (ZF.modelsKP ZD) om
  obtain ⟨y,py⟩ := ZF.exists_cartesianProduct ZN IN (a.j c.w) h
  have image := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    a.i.map a.i.inj a.i.full py
  obtain rfl := ZD.1.eq_of_same_members Y (a.i.map y) (fun x => (prod x).trans (image x).symm)
  obtain ⟨f,pf⟩ := ZF.fseq_space_exists_l IN ZN om y
  have imageF := image_fseq_l ZN ZD a.i.map a.i.inj a.i.full om out pf
  obtain rfl := ZD.1.eq_of_same_members F (a.i.map f) (fun x => (words x).trans (imageF x).symm)
  have zN : N.Models ZF := ZN
  obtainₛ idω, hid := ⟪idₛ(a.j c.w)⟫ using IN
  have cy := ZF.countable_product_l IN ZN om ⟨idω,hid.1⟩ small py
  have cf := ZF.countable_fseq_l IN ZN om cy pf
  exact ⟨countable_pullback_subset c s a cf pos.1,countable_pullback_subset c s a cf neg.1⟩

end UltimateL.Sealing
