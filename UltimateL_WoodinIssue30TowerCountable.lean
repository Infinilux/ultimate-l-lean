import UltimateL_WoodinIssue30LocalHeights
/-!
# Steel 6.5: in the same bounded tower extension every old lower set is countable

This uses actual tower stationarity in the small ground, not an external
enumeration of the hull or well-foundedness of the quotient.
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

theorem ct_count_set (C : M.Models ZFC) (hw : M.IsOmega w)
    (hwδ : M.mem w δ) (lim : M.IsLimitOrdinal δ)
    (rank : V_d I δ V) (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (O : Cond_order_d M P R P) {G : M.Domain → Prop} (g : Generic_d M P R P G)
    (e : FullMap M (extension_l M Z P R P G))
    (ground : ∀ a, Gval_d M P R P G a (e.map a)) (ha : M.mem A V) :
    let E := extension_l M Z P R P G
    E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g)))
      (e.map A) (e.map w) := by
  let z := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP z)
  obtain ⟨D,dv,ad,wd⟩ := v_joint_bound_l I rank ha (ZF.v_ordinal_mem_l I Z rank hwδ)
  obtain ⟨c,Y,hc,union,sub⟩ := ct_generic_support_l C hw lim rank carrier order g dv
  obtain ⟨i,hi⟩ := ft_countable_condition_l C hw rank (Ct_carrier_d.refines_l I carrier)
    order O g hc union (fun a h => sub a (wd a h)) ((carrier c).mp (g.proper _ hc).1).2
    e.map e.inj e.full ground
  obtainₛ j,hj := ⟪(e.map A) ↪ (e.map Y)⟫ using J via (fun a h => by
    obtain ⟨b,hb,rfl⟩ := (e.full A a).mp h
    exact e.mem.mpr (sub _ (ad b hb)))
  exact ZF.exists_compositionInjection z J hj hi

#print axioms ct_count_set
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


theorem local_carrier :
    Ct_carrier_d iₜ nₜ (s.localLevel hw q t u ut) Qᵤ := by
  intro a
  have h := (s.level_rich hw q t).cond (s.level_zfc hw q t) s.native
    (A':=a) (V':=s.localLevel hw q t u ut) (s.level_omega hw q t)
  rw [s.level_n hw q t] at h
  exact (u.order.carrier (eₜ.map a)).trans h.symm

theorem local_tower :
    ∃ S, Cond_order_d Lₜ Qᵤ S Qᵤ ∧ Generic_d Lₜ Qᵤ S Qᵤ Gᵤ ∧
      ∀ a b, Entry_d Lₜ a b S ↔ Lₜ.mem a Qᵤ ∧ Lₜ.mem b Qᵤ ∧ Ft_le_d a b := by
  obtain ⟨S,O,g,ord⟩ := s.local_generic hw q t u ut
  refine ⟨S,O,g,?_⟩
  intro a b
  have le := Rich.towerLe (s.level_zfc hw q t) s.native eₜ (A':=a) (B':=b)
  rw [ord,u.order.order,le]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.1,h.2.1,h.2.2⟩⟩

theorem countable_below :
    ∃ S, ∃ O : Cond_order_d Lₜ Qᵤ S Qᵤ, ∃ g : Generic_d Lₜ Qᵤ S Qᵤ Gᵤ,
      let E := extension_l Lₜ zₜ Qᵤ S Qᵤ Gᵤ
      (∀ a b, Entry_d Lₜ a b S ↔ Lₜ.mem a Qᵤ ∧ Lₜ.mem b Qᵤ ∧ Ft_le_d a b) ∧
      ∃ e : FullMap Lₜ E, (∀ a, Gval_d Lₜ Qᵤ S Qᵤ Gᵤ a (e.map a)) ∧
        ∀ A, Lₜ.mem A (s.localLevel hw q t u ut) →
          E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O zₜ g)))
            (e.map A) (e.map nₜ) := by
  obtain ⟨S,O,g,ord⟩ := s.local_tower hw q t u ut
  obtain ⟨a,ha⟩ := g.inhabited
  obtain ⟨j,c,full,inj⟩ := check_map_l O zₜ g ha
  have ground d : Gval_d Lₜ Qᵤ S Qᵤ Gᵤ d (j d) :=
    (gval_check_map_l O zₜ g ha j c d (j d)).mpr rfl
  obtain ⟨lim,hwδ⟩ := s.local_limit hw q t u ut
  exact ⟨S,O,g,ord,⟨j,inj,full⟩,ground,fun _ h =>
    ct_count_set (s.level_zfc hw q t) (s.level_omega hw q t) hwδ lim
      (s.local_rank hw q t u ut) (s.local_carrier hw q t u ut) ord O g ⟨j,inj,full⟩ ground h⟩

end SmallFactor
#print axioms SmallFactor.local_carrier
#print axioms SmallFactor.countable_below
end UltimateL.Intro.WeakCollapse.Steel66
