import UltimateL_FullBoxApplication
import UltimateL_WoodinSupercompact

/-!
# The actual images of the three parameters in Theorem 3.4

The low rank restriction is sufficient for all the arguments passed to
the box. The forward inclusion is here proved without a reverse-inclusion
hypothesis. The final two-sided statement explicitly separates Steel's
direction. As in FullBoxApplication, the ground is externally countable
and well-founded.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (wf : WellFounded M.mem) (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles CM)
    {w δ V P U : M.Domain} {J : M.Domain → Prop} (sc : SupercompactAt I δ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P)

include high in
theorem woodin_below_high (hs : SupercompactAt I δ) : Woodin_d I δ := by
  obtain ⟨_,_,card,_⟩ := hs.1
  obtain ⟨_,da,reg,st⟩ := high δ card.1
  obtain ⟨_,at',regT,stT⟩ := high _ reg.isCardinal.1
  exact SC.woodin_of_ranks (C := CM) hs da reg st at' regT stT

local_alias "WD" => woodin_below_high CM high sc
local_alias "T" => actualFull CM order g hw WD rank carrier
local_alias "D" => extension_l M Z P U P J
local_alias "ZD" => preserves_zf_l (ft_order_l Z carrier order) Z g
variable {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
include wf onto high sc real good

theorem actual_full_forward :
    ∃ u r x : D.Domain,
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j w) u ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j R) r ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j Γ) x ∧
      Baire_d (kp_pair_l (ZF.modelsKP ZD)) u r ∧ TopPhi (M := D) u r x := by
  obtain ⟨ω,ow,_,ab⟩ := sc.1
  have wd : M.mem w δ := ow.eq_l Z.1 hw ▸ ab
  obtain ⟨wo,ro,go⟩ := parameters_low Z (inaccessible CM sc).2.2 rank wd real
    (Γ := Γ) (fun A hA => ((good A).mp hA).1)
  let u := low CM order g hw rank carrier T w wo
  let r := low CM order g hw rank carrier T R ro
  let x := low CM order g hw rank carrier T Γ go
  have max := full_maximality CM wf enum onto high sc order g hw rank carrier T
  exact ⟨_,_,_,T.copy u,T.copy r,T.copy x,
    full_forward CM order g hw rank carrier T max real good u r x rfl rfl rfl⟩

theorem actual_full_with_steel
    (steel : FullSteel CM order g hw rank carrier T R Γ) :
    ∃ u r x : D.Domain,
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j w) u ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j R) r ∧
      Fe_collapse_d Z order g T.e.map V T.q T.f (T.j Γ) x ∧
      Baire_d (kp_pair_l (ZF.modelsKP ZD)) u r ∧ TopGamma (M := D) u r x :=
  actual_full_sealing CM order g hw WD rank carrier
    (full_maximality CM wf enum onto high sc order g hw rank carrier T) real good steel

end UltimateL.Seed
