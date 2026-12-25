import UltimateL_WoodinIssue30RestrictedGeneric
/-!
# Steel 6.5: check names versus tables, with no ZF assumption at the top

This finite sentence reflects both conversions. In particular the
table converting an old name has inputs from the old set only.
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


section
variable (ext : Extensional M)
set_predicate AcceptSet / acceptSet_m (a τ x p) in M using ext :=
  ⟪∃ t, Check_d(a,x,t) ∧ Rd_entry_d(t,p,τ)⟫
end

section
variable (J : M.Models KP)
local_alias "I₁" => kp_pair_l J

set_predicate TableLaw / tableLaw_m (v:2) bound in M using I₁,J.1 :=
  ⟪∀ a ∈ v[1] , ∃ D, Formula.satisfies_isCartesianProduct_iff(D,v[0] ,v[0] ) ∧
    (∀ τ, ∃ F, ∀ d ∈ D, ∀ c ∈ v[1] , (Rd_entry_d(d,c,F) ↔ AcceptSet(a,τ,d,c))) ∧
    (∀ F, ∃ τ, Ck_bound_d(v[1] ,a,D,τ) ∧ Name_d(v[1] ,τ) ∧
      ∀ d ∈ D, ∀ c ∈ v[1] , (Rd_entry_d(d,c,F) ↔ AcceptSet(a,τ,d,c)))⟫
end

noncomputable def tableQ : Lr_formula := ⟨2,tableLaw_m,tableLaw_m_freeClosed⟩

include C in
theorem table_law (ρ : Env M 2) : Formula.satisfies ρ tableLaw_m := by
  rw [tableLaw_sat_l k]
  let w := ρ.bound 0
  let Q := ρ.bound 1
  intro a aq
  change M.mem a Q at aq
  obtainₛ D, prod := ⟪w × w⟫ using I
  refine ⟨D,prod,?_,?_⟩
  · intro τ
    obtainₛ P, sq := ⟪D × Q⟫ using I
    obtain ⟨F,_,read⟩ := ct_name_accept_l Z (b:=a) (τ:=τ) sq
    exact ⟨F,fun d hd c hc => (read d c).trans
      ⟨fun h => h.2.2,fun h => ⟨hd,hc,h⟩⟩⟩
  · intro F
    obtain ⟨τ,bd,read⟩ := ct_accept_name_l Z (B:=D) (F:=F) aq
    refine ⟨τ,bd,bd.name_l Z aq,?_⟩
    intro d hd c hc
    constructor
    · intro dc
      obtain ⟨t,dt,_⟩ := zf_check_l M Z aq d
      exact ⟨t,dt,(read t c).mpr ⟨hc,d,hd,dt,dc⟩⟩
    · rintro ⟨t,dt,tc⟩
      obtain ⟨_,d',_,dt',dc⟩ := (read t c).mp tc
      obtain rfl := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair k) a d d' t dt dt'
      exact dc

include C in
theorem MapOn.tables (left : MapOn X Φ π) (q : tableQ ∈ Φ)
    (K : N.Models KP) (w Q a : N.Domain) (aq : N.mem a Q) :
    ∃ D, N.IsCartesianProduct J₀ D w w ∧
      (∀ τ, ∃ F, ∀ d, N.mem d D → ∀ c, N.mem c Q →
        (Rd_entry_d (M:=N) d c F ↔ AcceptSet (M:=N) a τ d c)) ∧
      (∀ F, ∃ τ, Ck_bound_d (M:=N) Q a D τ ∧ Name_d N Q τ ∧
        ∀ d, N.mem d D → ∀ c, N.mem c Q →
          (Rd_entry_d (M:=N) d c F ↔ AcceptSet (M:=N) a τ d c)) := by
  let ρ : Env N 2 := ⟨fun i => [w,Q].get i,fun _ => w⟩
  have h := left.sat tableQ q ρ
  change Formula.satisfies ρ tableLaw_m ↔ Formula.satisfies (image_env_l π ρ) tableLaw_m at h
  have e := h.mpr (table_law (C:=C) _)
  rw [tableLaw_sat_l K] at e
  exact e a aq

#print axioms MapOn.tables
end UltimateL.Intro.WeakCollapse.Steel66
