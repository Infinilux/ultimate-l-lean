import UltimateL_SteelRange
import UltimateL_Intro_TailColor

/-!
# The FMW part of the countable-tower range pairs

`countable_steel_of_range` reduces the countable-tower reverse inclusion to
`RangePairs CD a.i (a.j w) A` for every `A ⊆ i(j R)` with `UniversalBaire_D(A)`.
All components of `RangePairs` except the last pair of range clauses
(`∃ t, i.map t = T` and `∃ s, i.map s = S`) follow directly from the
Feng–Magidor–Woodin theorem inside `D = V[J]` via `theorem32 CD`.

This file isolates that unconditional part: `countable_outer_trees`.
The residual obligation is only that the two trees can be chosen in the
range of the countable collapse `a.i`.

It also proves the real-coverage consequence for subsets of `ω`:
`realCover_subset_omega`.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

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
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "N" => ft_structure_l Z order g
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "JD" => kp_pair_l (ZF.modelsKP ZD)

include hw rank carrier in
/-- The `RangePairs` components that are unconditional: everything except the
requirement that the two trees lie in the range of the collapse `a.i`. -/
theorem countable_outer_trees (wd : Woodin_d I δ) {R : M.Domain} {A : D.Domain}
    (real : Baire_d I w R)
    (sub : D.MemberSubset A (a.i.map (a.j R)))
    (ub : UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A) :
    ∀ P' Q', Cond_order_d N P' Q' P' →
      ∃ H Y F T S, D.IsOrdinal H ∧ D.IsCartesianProduct JD Y (a.i.map (a.j w)) H ∧
        Fseq_space_d JD (a.i.map (a.j w)) Y F ∧ Tree_d (M := D) F T ∧ Tree_d (M := D) F S ∧
        (∀ x, Fn0_d (a.i.map (a.j w)) (a.i.map (a.j w)) x →
          (Tp_projection_d JD (a.i.map (a.j w)) (a.i.map (a.j w)) Y F T x ↔ D.mem x A) ∧
          (Tp_projection_d JD (a.i.map (a.j w)) (a.i.map (a.j w)) Y F S x ↔ ¬ D.mem x A)) ∧
        Cr_force_cover_d (M := D) (a.i.map P') (a.i.map Q') (a.i.map (a.j w)) Y F T S := by
  intro P' Q' ord
  have realD : Baire_d JD (a.i.map (a.j w)) (a.i.map (a.j R)) :=
    countable_reals CM order g hw wd rank carrier a real
  have fmw : UltimateL.Intro.FMW ZD := theorem32 CD
  have tree : TreeUB ZD (a.i.map (a.j w)) A := (fmw realD sub).mp ub
  have ordD : Cond_order_d D (a.i.map P') (a.i.map Q') (a.i.map P') :=
    image_cond_order_l (ZF.modelsKP ZN) ZD.1 a.i.map a.i.inj a.i.full ord
  obtain ⟨H,Y,F,T,S,oh,prod,words,t,s,sec,cover⟩ := tree (a.i.map P') (a.i.map Q') ordD
  exact ⟨H,Y,F,T,S,oh,prod,words,t,s,sec,cover⟩

end Countable

section RealCover

variable {N : Structure.{u}} {D : Structure.{v}} (ZN : N.Models ZF) (ZD : D.Models ZF)
    (i : FullMap N D) {w : N.Domain}

/-- `i` covers all the real functions at its image omega: every real of `D`
is the `i`-image of a real of `N`. This is exactly the form supplied by
`ct_reals_l` for the countable tower collapse. -/
def RealCover (i : FullMap N D) (w : N.Domain) : Prop :=
  ∀ y, Fn0_d (i.map w) (i.map w) y → ∃ x, Fn0_d w w x ∧ i.map x = y

include ZN ZD in
/-- From real coverage, every subset of the omega (every `D`-real viewed as a
set of naturals) is in the range of the collapse. -/
theorem realCover_subset_omega
    (hRC : RealCover i w)
    {d e : D.Domain} (hd : D.mem d (i.map w)) (he : D.mem e (i.map w)) (hde : d ≠ e)
    {S : D.Domain} (hsub : D.MemberSubset S (i.map w)) :
    ∃ s : N.Domain, i.map s = S := by
  classical
  obtain ⟨r, hr⟩ := UltimateL.Intro.Category.char_exists ZD hd he S
  have hrd : Fn0_d (i.map w) (i.map w) r := hr.1
  obtain ⟨f, hf, hfr⟩ := hRC r hrd
  obtain ⟨d0, _, hd0⟩ := (i.full w d).mp hd
  obtainₛ s, hs := ⟪x ∈ w | rd_entry0_sat_l(x, d0, f)⟫ using (kp_pair_l (ZF.modelsKP ZN))
  have hfK : ∀ p, N.mem p f → ∃ a b, KPair_d N p a b := by
    intro p hp
    obtain ⟨a, _, b, _, hk⟩ := hf.1 p hp
    exact ⟨a, b, hk⟩
  refine ⟨s, ?_⟩
  apply ZD.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (i.full s y).mp hy
    obtain ⟨hxw, hxv⟩ := (hs x).mp hx
    have h3 : Rd_entry_d (i.map x) (i.map d0) (i.map f) :=
      (image_entries_l i.map i.full hfK (i.map x) (i.map d0)).mpr ⟨x, d0, hxv, rfl, rfl⟩
    have h4 : Rd_entry_d (i.map x) d r := by rwa [hd0, hfr] at h3
    exact (UltimateL.Intro.Category.Char.digit hr hde (i := i.map x) (i.mem.mpr hxw)).mp h4
  · intro hy
    have hyw : D.mem y (i.map w) := hsub y hy
    obtain ⟨x, hxw, rfl⟩ := (i.full w y).mp hyw
    have h1 : Rd_entry_d (i.map x) d r :=
      (UltimateL.Intro.Category.Char.digit hr hde (i := i.map x) (i.mem.mpr hxw)).mpr hy
    rw [← hd0, ← hfr] at h1
    obtain ⟨a, b, eab, hax, hbd⟩ :=
      (image_entries_l i.map i.full hfK (i.map x) (i.map d0)).mp h1
    have hax' : a = x := i.inj hax
    have hbd' : b = d0 := i.inj hbd
    rw [hax', hbd'] at eab
    exact (i.full s (i.map x)).mpr ⟨x, (hs x).mpr ⟨hxw, eab⟩, rfl⟩

end RealCover

#print axioms countable_outer_trees
#print axioms realCover_subset_omega
#check countable_outer_trees
#check realCover_subset_omega
end UltimateL.Sealing
