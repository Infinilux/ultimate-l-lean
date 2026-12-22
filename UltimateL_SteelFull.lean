import UltimateL_FullSealing

/-! Full tower. The bounded collapse covers *all* sets of reals.
Only reflection of the UB test into the unbounded quotient remains.
This file does not assume an elementary collapse map. -/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P)
    (a : FullPresentation CM order g hw rank carrier)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "B" => rt_model_l (M := N) (a.j V) a.ne
local_alias "CN" => ft_models_zfc_l CM hw rank (Ft_carrier_d.refines_l I carrier) order g
local_alias "ZN" => ZFC.models_zf_l CN

theorem full_subset_lift (r : B.Domain) {A : D.Domain}
    (sub : D.MemberSubset A (a.i.map r)) :
    ∃ b : B.Domain, a.i.map b = A ∧ N.MemberSubset b.val r.val ∧
      ∀ c : B.Domain, a.i.map c = A → c = b := by
  have lowR := (a.onto _).mpr ⟨r,rfl⟩
  obtain ⟨b,rfl⟩ := (a.onto _).mp (v_subset_mem_l _ a.height lowR sub)
  refine ⟨b,rfl,?_,fun _ h => a.i.inj h⟩
  intro y hy
  let t : B.Domain := ⟨y,a.trans _ b.property _ hy⟩
  have mem := image_member_l a.i.map a.i.inj a.i.full (a := t) (b := b)
  exact (image_member_l a.i.map a.i.inj a.i.full (a := t) (b := r)).mp
    (sub _ (mem.mpr hy))

/-- The test makes no reference to Γ. All forcing notions in N are
quantified over, even those above the domain of the collapse. -/
def FullTreeReflection (R : M.Domain) : Prop :=
  ∀ u r : B.Domain, u.val = a.j w → r.val = a.j R →
    ∀ b : B.Domain, N.MemberSubset b.val r.val →
    UniversalBaire (M := D) (a.i.map u) (a.i.map r) (a.i.map b) →
    TreeUB ZN u.val b.val

theorem full_steel_iff_tree (wd : Woodin_d I δ) {R Γ : M.Domain}
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    FullSteel CM order g hw rank carrier a R Γ ↔
      FullTreeReflection CM order g hw rank carrier a R := by
  have el : Elementary a.j := full_elementary CM order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 CM)).mp good
  obtain ⟨_,gn⟩ := gamma_elementary Z ZN a.j el real gamma
  constructor
  · intro steel u r hu hr b sub ub
    obtain ⟨ω,_,hω,above,regular,_,_,_⟩ := wd
    obtain rfl := hω.eq_l Z.1 hw
    obtain ⟨_,_,go⟩ := parameters_low Z regular.isLimitOrdinal rank above real
      (Γ := Γ) (fun A hA => ((good A).mp hA).1)
    let x := low CM order g hw rank carrier a Γ go
    have sb : D.MemberSubset (a.i.map b) (a.i.map r) := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := (a.i.full b _).mp hy
      exact (a.i.full r _).mpr ⟨t,sub _ ht,rfl⟩
    have mem := steel u r x hu hr rfl _ sb ub
    rw [hu]
    exact ((gn b.val).mp ((image_member_l a.i.map a.i.inj a.i.full
      (a := b) (b := x)).mp mem)).2
  · intro reflect u r x hu hr hx A sub ub
    obtain ⟨b,rfl,sb,_⟩ := full_subset_lift CM order g hw rank carrier a r sub
    have tree := reflect u r hu hr b sb ub
    rw [hu] at tree
    rw [hr] at sb
    apply (image_member_l a.i.map a.i.inj a.i.full).mpr
    change N.mem b.val x.val
    rw [hx]
    exact (gn _).mpr ⟨sb,tree⟩

#print axioms full_subset_lift
#print axioms full_steel_iff_tree
end UltimateL.Sealing
