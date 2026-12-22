import UltimateL_SteelPull

/-! A sufficient condition stated entirely on the outer complementing
trees. The forcing assertion, the real set and the sections are external.
Only the two trees must be in the range when the map covers ordinals.
No assumption that the set itself has a preimage is made. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

section Range
variable {N : Structure.{u}} {D : Structure.{v}}
    (C : N.Models ZFC) (CD : D.Models ZFC) (i : FullMap N D)
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZD)

def RangePairs (w : N.Domain) (A : D.Domain) : Prop :=
  ∀ P Q, Cond_order_d N P Q P →
    ∃ H Y F T S, D.IsOrdinal H ∧ D.IsCartesianProduct J Y (i.map w) H ∧
      Fseq_space_d J (i.map w) Y F ∧ Tree_d (M := D) F T ∧ Tree_d (M := D) F S ∧
      (∀ x, Fn0_d (i.map w) (i.map w) x →
        (Tp_projection_d J (i.map w) (i.map w) Y F T x ↔ D.mem x A) ∧
        (Tp_projection_d J (i.map w) (i.map w) Y F S x ↔ ¬ D.mem x A)) ∧
      Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w) Y F T S ∧
      (∃ t, i.map t = T) ∧ ∃ s, i.map s = S

theorem localTrees_of_range (wf : WellFounded N.mem)
    (cnt : ∃ f : Nat → D.Domain, Function.Surjective f)
    (ordinals : ∀ H, D.IsOrdinal H → ∃ h, i.map h = H)
    {w : N.Domain} {A : D.Domain} (hw : N.IsOmega w) (pairs : RangePairs CD i w A) :
    LocalTrees Z i w A := by
  have om := image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP ZD) hw
  intro P Q ord
  obtain ⟨H,Y,F,_,_,oh,prod,space,pos,neg,sec,cov,⟨t,rfl⟩,s,rfl⟩ := pairs P Q ord
  obtain ⟨h,rfl⟩ := ordinals H oh
  obtain ⟨y,py⟩ := ZF.exists_cartesianProduct Z I w h
  have p' := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    i.map i.inj i.full py
  obtain rfl := ZD.1.eq_of_same_members Y (i.map y) (fun a => (prod a).trans (p' a).symm)
  obtain ⟨f,pf⟩ := ZF.fseq_space_exists_l I Z hw y
  have f' := image_fseq_l Z ZD i.map i.inj i.full hw om pf
  obtain rfl := ZD.1.eq_of_same_members F (i.map f) (fun a => (space a).trans (f' a).symm)
  have tree {b} (tb : Tree_d (M := D) (i.map f) (i.map b)) : Tree_d (M := N) f b :=
    ⟨fun x hx => i.mem.mp (tb.1 _ (i.mem.mpr hx)),fun x hx z hz sub =>
      i.mem.mp (tb.2 _ (i.mem.mpr hx) _ (i.mem.mpr hz)
        ((image_subset_iff_l i.map i.inj i.full).mpr sub))⟩
  have ot := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZD) i.map i.inj i.full).mpr oh
  refine ⟨h,y,f,t,s,ot,py,pf,tree pos,tree neg,?_,
    force_cover_down C CD i wf cnt hw ord py pf (tree pos) (tree neg) cov⟩
  intro x fx
  have fn := fn0_function_l (ZF.modelsKP Z) fx
  have out := image_function_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    i.map i.inj i.full fn
  have sides := sec (i.map x) (fn0_of_function_l (ZF.modelsKP ZD) out)
  have abs {b} (tb : Tree_d (M := N) f b) :
      Tp_projection_d I w w y f b x ↔
      Tp_projection_d J (i.map w) (i.map w) (i.map y) (i.map f) (i.map b) (i.map x) :=
    ⟨Tp_projection_d.image_l Z ZD i.map i.inj i.full py,
      tp_projection_reflect_l Z ZD i.map i.inj i.full hw om (ZFC.dc_l I C hw) py pf tb fn⟩
  exact ⟨(abs (tree pos)).trans sides.1,(abs (tree neg)).trans sides.2⟩
end Range

section Countable
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ct_carrier_d I w V P)
    (a : CountablePresentation CM order g)
local_alias "D" => extension_l M Z P U P J
local_alias "O" => ct_order_l Z carrier order
local_alias "CD" => preserves_zfc_l O CM g
local_alias "CN" => ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g

include hw rank in
theorem countable_steel_of_range (wf : WellFounded M.mem)
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (ordinals : ∀ H, D.IsOrdinal H → ∃ h, a.i.map h = H)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (pairs : ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      RangePairs CD a.i (a.j w) A) :
    SteelInclusion CM order g a (w := w) R Γ := by
  apply (countable_steel_iff_trees CM order g hw rank carrier a real good).mpr
  intro A sub ub
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 CM)).mp good
  obtain ⟨rn,_⟩ := gamma_elementary Z (ZFC.models_zf_l CN) a.j el real gamma
  obtain ⟨enum,onto⟩ := cnt
  have ext := extension_countable_l (B := P) (R := U) (z := P) (G := J) Z enum onto
  have we := RankTransfer.extension_wf Z O g wf
  exact localTrees_of_range CN CD a.i
    (Subrelation.wf (fun {_ _} h => a.i.mem.mpr h) (InvImage.wf a.i.map we))
    ext ordinals rn.1 (pairs A sub ub)
end Countable
#print axioms countable_steel_of_range
end UltimateL.Sealing
