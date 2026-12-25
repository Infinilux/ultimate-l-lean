import UltimateL_WoodinIssue30FiveBirth
/-!
# Returning the actual left-window set to the original fixed test

There is no separately supplied Hom* witness or positive answer in the
target. A common square is still required; the target need not be the
left model of the forcing calculation.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))
  (s p x f g : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (tree : d.map (m.bound 2) = j.map s)
  (cond : d.map (m.bound 4) = j.map p) (px : d.map (m.bound 5) = j.map x)
  (pf : d.map (m.bound 6) = j.map f) (pg : d.map (m.bound 7) = j.map g)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

local_alias "χ" => issue30VirtualReadSchema ψ
local_alias "row₅" => issue30Args p s x f g




local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
local_alias "J" => kp_pair_l (ZF.modelsKP zT)
local_alias "E" => d.map (m.bound 9)
local_alias "Rstar" => d.map (m.bound 3)


open RankMarker OrdinaryMeasures Pmax
include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2100000 in
theorem returns_of_five {N V : Structure.{0}} (zn : N.Models ZF) (zv : V.Models ZF)
    (h : FullMap M N) (i : FullMap T V) (r : FullMap N V)
    (square : ∀ a, i.map (j.map a) = r.map (h.map a))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP zn)) (h.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP zn)) (h.map w))
    (align : i.map Rstar = r.map R) :
    ∃ Y, r.map Y = i.map E ∧ GhFixedGoal (M:=N) (h.map x) (h.map f) (h.map g) Y R ∧
      GhTwoSuslin zn (h.map w) R Y := by
  obtain ⟨birth,pass⟩ := birth_of_five C hw lim wl cof ψ L orig j ground
    s p x f g zd d m old origR tree cond px pf pg
  have passed := (full_goal i _ _ _ _ _).mp pass
  rw [square,square,square] at passed
  exact bounded_hom_fixed_witness C L orig ground zn zv h i r square real dc origR align
    hw (unbounded_card C lim wl cof) birth passed

#print axioms returns_of_five

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2100000 in
theorem marked_of_five {N V : Structure.{0}} (zn : N.Models ZF) (zv : V.Models ZF)
    (h : FullMap M N) (i : FullMap T V) (r : FullMap N V)
    (square : ∀ a, i.map (j.map a) = r.map (h.map a))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP zn)) (h.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP zn)) (h.map w))
    (align : i.map Rstar = r.map R) :
    GhMarkedSCSBasis zn (h.map w) R (h.map x) (h.map f) (h.map g) := by
  intro _
  obtain ⟨Y,_,goal,trees⟩ := returns_of_five C hw lim wl cof ψ L orig j ground
    s p x f g zd d m old origR tree cond px pf pg zn zv h i r square real dc align
  exact ⟨Y,goal,trees⟩

/- If the left model itself includes the ground, not just its reals, the
returned set really is the same successful set in slot nine. -/
include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2200000 in
theorem same_set_of_five (h : FullMap M D) (inside : ∀ a, j.map a = d.map (h.map a))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP zd)) (m.bound 0)) :
    GhFixedGoal (M:=D) (m.bound 5) (m.bound 6) (m.bound 7) (m.bound 9) (m.bound 3) ∧
    GhTwoSuslin zd (m.bound 0) (m.bound 3) (m.bound 9) := by
  obtain ⟨_,real,_,_,_,win⟩ := (fromLeft_sat_l ψ zd m).mp old
  obtain ⟨omega,_⟩ := ground_position C hw ψ L orig j ground zd d m old
  have ow : m.bound 0 = h.map w := d.inj (omega.trans (inside _))
  have pass := ((issue30_psi_identified zd _ _ win win).2.2 _ _ real).2
  refine ⟨pass,?_⟩
  change Baire_d (kp_pair_l (ZF.modelsKP zd)) (m.bound 0) (m.bound 3) at real
  rw [ow] at dc real ⊢
  obtain ⟨Y,eq,_,trees⟩ := returns_of_five C hw lim wl cof ψ L orig j ground
    s p x f g zd d m old origR tree cond px pf pg zd zT h (FullMap.identity T) d
      inside real dc rfl
  exact (d.inj (show d.map Y = d.map (m.bound 9) from eq)) ▸ trees

#print axioms marked_of_five
#print axioms same_set_of_five
end UltimateL.Intro.WeakCollapse.Steel66
