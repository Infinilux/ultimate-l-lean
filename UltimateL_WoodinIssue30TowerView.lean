import UltimateL_WoodinIssue30TowerCountable
/-! # Standard top and check embedding of an actual tower slice. -/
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

structure TowerView (C : M.Models ZFC) (w δ V P : M.Domain) (g : M.Domain → Prop) where
  omega : M.IsOmega w
  low : M.mem w δ
  limit : M.IsLimitOrdinal δ
  rank : V_d I δ V
  carrier : Ct_carrier_d I w V P
  order : M.Domain
  read : ∀ a b, Entry_d M a b order ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b
  po : Cond_order_d M P order P
  generic : Generic_d M P order P g
  one : M.Domain
  top : ∀ p, M.mem p P → Entry_d M p one order
  unit : g one
  j : FullMap M (extension_l M Z P order P g)
  check : ∀ x t, Check_d M one x t → Qval_d M P order P g t (j.map x)

namespace TowerView
variable {g : M.Domain → Prop} (u : TowerView C w δ V P g)

noncomputable abbrev ext := extension_l M Z P u.order P g

theorem zfc : u.ext.Models ZFC := preserves_zfc_l u.po C u.generic

theorem ground (a : M.Domain) : Gval_d M P u.order P g a (u.j.map a) :=
  (gval_check_map_l u.po Z u.generic u.unit u.j.map u.check a _).mpr rfl

theorem count {x : M.Domain} (hx : M.mem x V) :
    u.ext.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l u.zfc)))
      (u.j.map x) (u.j.map w) :=
  ct_count_set C u.omega u.low u.limit u.rank u.carrier u.read u.po u.generic u.j u.ground hx

end TowerView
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


theorem slice_exists :
    Nonempty (TowerView (s.level_zfc hw q t) nₜ (s.localHeight hw q t u ut)
      (s.localLevel hw q t u ut) Qᵤ Gᵤ) := by
  obtain ⟨S,O,g,ord⟩ := s.local_tower hw q t u ut
  have carrier := s.local_carrier hw q t u ut
  obtain ⟨lim,hwδ⟩ := s.local_limit hw q t u ut
  have rank := s.local_rank hw q t u ut
  have hw' := s.level_omega hw q t
  obtain ⟨a,ha,top⟩ := ct_top_l (s.level_zfc hw q t) hw' lim rank carrier ord
  obtain ⟨p,hp⟩ := g.inhabited
  have ga := g.upward p a hp ha (top p (g.proper p hp).1)
  obtain ⟨j,c,full,inj⟩ := check_map_l O zₜ g ga
  exact ⟨⟨hw',hwδ,lim,rank,carrier,S,ord,O,g,a,top,ga,⟨j,inj,full⟩,c⟩⟩

noncomputable def slice : TowerView (s.level_zfc hw q t) nₜ (s.localHeight hw q t u ut)
    (s.localLevel hw q t u ut) Qᵤ Gᵤ :=
  Classical.choice (s.slice_exists hw q t u ut)

end SmallFactor
#print axioms SmallFactor.slice_exists
#print axioms TowerView.count
end UltimateL.Intro.WeakCollapse.Steel66
