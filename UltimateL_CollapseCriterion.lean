import UltimateL_FiniteMatching

/-! # The §3.7 matching condition as a single finite-table problem

One condition must force that one name gives Γ, the full collection of
universally Baire sets. A finite extension system rooted at that name
and the *actual* Γ of the countable tower suffices, and is necessary.
The characterization does not assume that an arbitrary collapse generic
has the comparison property. It does not construct a system for a
particular stationary tower.
-/
namespace UltimateL.Sealing.FiniteComparison
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro
universe u
section Syntax
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Collection / collection_m (a:1) bound in M using I, Z.1 satisfies collection_sat_l :=
  ⟪∃ w R, baire_sat_l(w,R) ∧ topGamma_sat_l(w,R,a[0])⟫

end Syntax

section Name
variable {M : Structure.{u}} (Z : M.Models ZF) {P U : M.Domain}
    {G : M.Domain → Prop} (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "V" => extension_l M Z P U P G

def NamesGamma (P U p τ : M.Domain) : Prop :=
  Forces_d M P U P collection_m ⟨fun _ => τ,fun _ => τ⟩ p

theorem names_iff {τ : M.Domain} {A : V.Domain} (q : Qval_d M P U P G τ A) :
    (∃ p, G p ∧ NamesGamma (M:=M) P U p τ) ↔
    Collection (preserves_zf_l ord Z g) (fun _ => A) := by
  exact (forcing_truth_l ord Z g collection_m collection_m_freeClosed
    ⟨fun _ => τ,fun _ => τ⟩ ⟨fun _ => A,fun _ => A⟩
    (fun t => by cases t <;> exact q)).trans (collection_sat_l (preserves_zf_l ord Z g) _)

theorem collection_exists : ∃ A : M.Domain, Collection Z (fun _ => A) := by
  obtain ⟨w,hw,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain ⟨R,hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtain ⟨Γ,top⟩ := topGamma_exists Z w R
  exact ⟨Γ,w,R,hr,top⟩

include Z ord g in
theorem generic_name :
    ∃ p τ, G p ∧ NamesGamma (M:=M) P U p τ ∧ Name_d M P τ := by
  obtain ⟨A,hA⟩ := collection_exists (preserves_zf_l ord Z g)
  obtain ⟨τ,name,q⟩ := value_name_l A
  obtain ⟨p,hp,force⟩ := (names_iff Z ord g q).mpr hA
  exact ⟨p,τ,hp,force,name⟩

end Name

variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "D" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZD" => preserves_zf_l O Z w.generic

/-- No quantifier over collapse generics or collapse extensions. Only
the countable tower extension D is given. The predicate on finite
states need not be decidable or belong to the ground. -/
def CriterionAt (Γ : D.Domain) : Prop :=
  ∃ K P U, Levy Z c.w c.δ K P U ∧
    ∃ p τ, NamesGamma (M:=c.M) P U p τ ∧
      ∃ test : State c.M D → Prop, System P U test ∧ test (p,[(τ,Γ)])

theorem criterion_iff (wf : WellFounded c.M.mem)
    {Γ : D.Domain} (coll : Collection ZD (fun _ => Γ)) :
    CriterionAt c w Γ ↔ ∃ h : Collapse c, SameUB c w wf h := by
  obtain ⟨u,R,hr,top⟩ := coll
  constructor
  · rintro ⟨K,P,U,levy,p,τ,force,test,sys,hs⟩
    obtain ⟨e,onto⟩ := c.count
    have enum : ∃ d : Nat → D.Domain, Function.Surjective d := extension_countable_l Z e onto
    let ord := Levy.poset Z levy
    obtain ⟨G,g,hp,eq⟩ := sys.realize Z wf (Window.wf c w wf) ord c.count enum hs
    obtain ⟨A,q,same⟩ := eq τ Γ List.mem_cons_self
    obtain ⟨v,S,hs,ub⟩ := (names_iff Z ord g q).mp ⟨p,hp,force⟩
    let h : Collapse c := ⟨K,P,U,levy,G,g⟩
    refine ⟨h,fun x => ?_⟩
    rw [represents_iff ZD (Window.wf c w wf) hr top,
      represents_iff (preserves_zf_l ord Z g) (forcing_wf Z wf ord g) hs ub,same]
  · rintro ⟨h,same⟩
    let ord := Levy.poset Z h.levy
    obtain ⟨A,ha⟩ := collection_exists (Collapse.zf c h)
    obtain ⟨τ,_,q⟩ := value_name_l A
    obtain ⟨p,hp,force⟩ := (names_iff Z ord h.generic q).mpr ha
    obtain ⟨v,S,hs,ub⟩ := ha
    refine ⟨h.K,h.P,h.U,h.levy,p,τ,force,_,
      valid_system Z wf (Window.wf c w wf) ord h.generic,hp,?_⟩
    intro σ B mem
    have pair : (σ,B) = (τ,Γ) := List.mem_singleton.mp mem
    cases pair
    refine ⟨A,q,SG_set.ext fun x => ?_⟩
    exact (represents_iff (Collapse.zf c h) (Collapse.wf c wf h) hs ub x).symm.trans
      ((same x).symm.trans (represents_iff ZD (Window.wf c w wf) hr top x))

def FiniteCriterion : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (Γ : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Collection (preserves_zf_l (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic) (fun _ => Γ) → CriterionAt c w Γ

theorem criterion_iff_matching : FiniteCriterion.{u} ↔ MatchingUB.{u} := by
  constructor
  · intro test c wf w
    obtain ⟨Γ,hΓ⟩ := collection_exists (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order) (ZFC.models_zf_l c.C) w.generic)
    exact (criterion_iff c w wf hΓ).mp (test c wf w Γ hΓ)
  · intro m c wf w _ hΓ
    exact (criterion_iff c w wf hΓ).mpr (m c wf w)

end UltimateL.Sealing.FiniteComparison
