import UltimateL_WoodinIssue30SliceBound
/-!
# Steel 6.5: a single prefix, a single upper tower, one absorption

The chosen old prefix and the new collapse filter are actual sets of
the same higher extension. All values in the lower tower extension, not
just a separately chosen name, enter the very same two-step model.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace TowerView
variable {Q : M.Domain} {g₀ g₁ : M.Domain → Prop}
    (u : TowerView C w δ V P g₀) (v : TowerView C w ε W Q g₁)
    (uv : M.mem δ ε) (cut : ∀ p, g₀ p ↔ g₁ p ∧ M.mem p P)


def Absorbed {A R : M.Domain} {h : M.Domain → Prop}
    (O : Cond_order_d M A R A) (gen : Generic_d M A R A h) : Prop :=
  let L := extension_l M Z A R A h
  let zL := preserves_zf_l O Z gen
  ∃ (e : FullMap M L) (H : v.ext.Domain) (B : M.Domain),
    (∀ a, Gval_d M A R A h a (e.map a)) ∧
    L.IsOmega (e.map w) ∧
    L.IsUncountableCardinal (kp_pair_l (ZF.modelsKP zL)) (e.map w) (e.map δ) ∧
    (∀ x, v.ext.mem x H ↔ ∃ p, h p ∧ v.j.map p = x) ∧
    Fseq_space_d I w δ B ∧
    ∃ U K, v.ext.MemberSubset K (v.j.map B) ∧ Cond_order_d L (e.map B) U (e.map B) ∧
      (∀ p q, Entry_d L p q U ↔ L.mem p (e.map B) ∧ L.mem q (e.map B) ∧ L.MemberSubset q p) ∧
      let hK := Em_generic_d e.map (fun p => v.ext.mem (v.j.map p) K)
      Generic_d L (e.map B) U (e.map B) hK ∧
      ∃ f : FullMap u.ext (extension_l L zL (e.map B) U (e.map B) hK),
        ∀ a, Gval_d L (e.map B) U (e.map B) hK (e.map a) (f.map (u.j.map a))

include uv cut in
theorem absorb {h : M.Domain → Prop} (O : Cond_order_d M A R A) (gen : Generic_d M A R A h)
    (card : M.IsUncountableCardinal I w δ) (fit : M.CardinalLessOrEqual I P δ)
    {μ} (lt : M.mem μ δ) (small : M.CardinalLessOrEqual I A μ)
    {Y : u.ext.Domain} (sub : u.ext.MemberSubset Y (u.j.map A))
    (read : ∀ p, h p ↔ u.ext.mem (u.j.map p) Y) :
    u.Absorbed v O gen := by
  have gy : Generic_d M A R A (fun p => u.ext.mem (u.j.map p) Y) :=
    (show h = fun p => u.ext.mem (u.j.map p) Y from funext fun p => propext (read p)) ▸ gen
  let z := ZFC.models_zf_l v.zfc
  obtain ⟨B,T,space,OB,ord,H,K,hit,subK,gK⟩ := u.fresh_collapse v uv cut
  obtain ⟨F,hs,eq,F',inj,full,gr,omega,card',U,K',sk,ok,law,gk,f,fi,ff,fg⟩ :=
    ct_absorb_prefix_l C z u.omega card u.po OB O u.top fit lt small space ord
      u.generic u.unit u.j.map u.j.inj u.j.full u.check v.j.map v.j.inj v.j.full
      hit subK gK sub gy
  have E : F = h := funext fun p => propext ((eq p).trans (read p).symm)
  subst F
  obtain ⟨H',subH,hh⟩ := ct_subsets_lift_l Z z u.po u.generic u.j.map u.ground v.j.map
    v.j.inj v.j.full hit sub
  have hits y : v.ext.mem y H' ↔ ∃ p, h p ∧ v.j.map p = y := by
    constructor
    · intro hy
      obtain ⟨p,_,rfl⟩ := (v.j.full A y).mp (subH y hy)
      exact ⟨p,(read p).mpr ((hh p).mp hy),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact (hh p).mpr ((read p).mp hp)
  exact ⟨⟨F',inj,full⟩,H',B,gr,omega,card',hits,space,U,K',sk,ok,law,gk,⟨f,fi,ff⟩,fg⟩

end TowerView
#print axioms TowerView.absorb
end UltimateL.Intro.WeakCollapse.Steel66
