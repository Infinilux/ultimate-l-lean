import UltimateL_WoodinIssue30UpperGeneric
/-!
# Arbitrary old-oracle tables and a prescribed new generic over the same tower

Trim tables before raising the height. Membership in the upper filter
alone would not require the deciding condition to belong to the old poset.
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

theorem Table.raise (K : N.Models KP) (i : FullMap N M)
    {g h : N.Domain → Prop} {A P : N.Domain}
    (cut : ∀ p, g p ↔ h p ∧ N.mem p P)
    (tab : Table i A g x) : Table i A h x := by
  obtain ⟨F,read⟩ := tab
  obtainₛ D,prod := ⟪A ×ₖ P⟫
  obtain ⟨S,cap⟩ := KP.intersection_exists_d K D F
  refine ⟨S,?_⟩
  intro a ha
  apply (read a ha).trans
  constructor
  · rintro ⟨p,gp,d,dp,hf⟩
    obtain ⟨hp,pp⟩ := (cut p).mp gp
    exact ⟨p,hp,d,dp,(cap d).mpr ⟨(prod d).mpr ⟨a,ha,p,pp,dp⟩,hf⟩⟩
  · rintro ⟨p,hp,d,dp,hs⟩
    obtain ⟨hd,hf⟩ := (cap d).mp hs
    obtain ⟨a',_,p',h',e⟩ := (prod d).mp hd
    obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective dp e
    exact ⟨p,(cut p).mpr ⟨hp,h'⟩,d,dp,hf⟩

#print axioms Table.raise
end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t

variable (v : s.stages.Stage) (vt : D.left.mem v.height t.height)
    (uv : D.left.mem u.height v.height)
local_alias "Gᵥ" => s.localFilter hw q t v
local_alias "Fᵤ" => s.slice hw q t u ut
local_alias "Fᵥ" => s.slice hw q t v vt


include q uv in
theorem low_cut (c : D.left.Domain) :
    s.lowFilter u c ↔ s.lowFilter v c ∧ D.left.mem c u.Q := by
  have sub := Ct_carrier_d.mono_l (kp_pair_l s.native) u.order.carrier v.order.carrier
    (v_transitive_l (kp_pair_l s.native) v.rank u.level (s.nested q v u uv).1)
  exact ⟨fun h => ⟨⟨h.1,sub _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

include q uv in
theorem raise_table {A : D.left.Domain} {x : M.Domain}
    (read : Table D.groundMap A (s.lowFilter u) x) :
    Table D.groundMap A (s.lowFilter v) x :=
  Table.raise s.native D.groundMap (s.low_cut q u v uv) read

include uv in
theorem local_cut (p : Lₜ.Domain) : Gᵤ p ↔ Gᵥ p ∧ Lₜ.mem p Qᵤ :=
  s.low_cut q u v uv (eₜ.map p)

include uv in
theorem actual_higher_generic {A R a : Lₜ.Domain} (bound : M.mem A.val v.level.val)
    (O : Cond_order_d Lₜ A R A) (ha : Lₜ.mem a A) :
    ∃ H K, (∀ y, Fᵥ.ext.mem y H ↔ ∃ p, Gᵤ p ∧ Fᵥ.j.map p = y) ∧
      Fᵥ.ext.MemberSubset K (Fᵥ.j.map A) ∧ Fᵥ.ext.mem (Fᵥ.j.map a) K ∧
      Generic_d Fᵤ.ext (Fᵤ.j.map A) (Fᵤ.j.map R) (Fᵤ.j.map A)
        (Em_generic_d Fᵤ.j.map (fun p => Fᵥ.ext.mem (Fᵥ.j.map p) K)) :=
  Fᵤ.generic_above Fᵥ uv (s.local_cut hw q t u ut v uv) bound O ha

end SmallFactor
#print axioms SmallFactor.raise_table
#print axioms SmallFactor.actual_higher_generic
end UltimateL.Intro.WeakCollapse.Steel66
