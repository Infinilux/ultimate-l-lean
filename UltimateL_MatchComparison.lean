import UltimateL_CommonOuter

/-!
# The exact remaining matching requirement for §3.7

Only equality of the two collections of represented universally Baire
sets needs to be arranged. It suffices to make this comparison by
matching individual sets, in the canonical small-graph universe. No
maps into a common outer model, compatibility of generics, agreement
on ordinals, equality of real spaces, or Jensen-level comparison need
to be provided. This module does *not* assert existence of the matching
collapse.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M N : Structure.{u}}

/-- The predicate only asks about the subset itself. It does not
refer to a collection Γ, an inclusion map, or a statement of sealing. -/
def RepresentsUB (Z : M.Models ZF) (wf : WellFounded M.mem) (x : SG_set.{u}) : Prop :=
  ∃ w R A, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ M.MemberSubset A R ∧
    UniversalBaire (M:=M) w R A ∧ ground_map_l M wf A = x

theorem represents_iff (Z : M.Models ZF) (wf : WellFounded M.mem)
    {w R Γ : M.Domain} (hr : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (hg : TopGamma (M:=M) w R Γ) (x : SG_set.{u}) :
    RepresentsUB Z wf x ↔ x ∈ ground_map_l M wf Γ := by
  rw [ground_map_full_l]
  constructor
  · rintro ⟨u,S,A,hs,sub,ub,eq⟩
    have eu := hs.1.eq_l Z.1 hr.1
    subst u
    have er := baire_unique_l _ Z.1 hs hr
    subst S
    exact ⟨A,(hg A).mpr ⟨sub,ub⟩,eq⟩
  · rintro ⟨A,hA,eq⟩
    exact ⟨w,R,A,hr,((hg A).mp hA).1,((hg A).mp hA).2,eq⟩

/-- Equality of actual elements in two full embeddings determines
their canonical collapse independent of the ambient universe. -/
theorem canonical_of_common {O : Structure.{v}} (wf : WellFounded M.mem)
    (wf' : WellFounded N.mem) (e : FullMap M O) (f : FullMap N O)
    (a : M.Domain) (b : N.Domain) (h : e.map a = f.map b) :
    ground_map_l M wf a = ground_map_l N wf' b := by
  induction a using wf.induction generalizing b with
  | h a ih =>
    apply SG_set.ext
    intro x
    rw [ground_map_full_l,ground_map_full_l]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,eq⟩ := (f.full b (e.map u)).mp (h ▸ e.mem.mpr hu)
      exact ⟨v,hv,(ih u hu v eq.symm).symm⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu,eq⟩ := (e.full a (f.map v)).mp (h.symm ▸ f.mem.mpr hv)
      exact ⟨u,hu,ih u hu v eq⟩

variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "D" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZD" => preserves_zf_l O Z w.generic

theorem Window.wf (wf : WellFounded c.M.mem) : WellFounded D.mem :=
  forcing_wf Z wf O w.generic

theorem Collapse.wf (wf : WellFounded c.M.mem) (h : Collapse c) :
    WellFounded (Collapse.extension c h).mem :=
  forcing_wf Z wf (Levy.poset Z h.levy) h.generic

/-- The single pointwise condition needed on the collapse filter. -/
def SameUB (wf : WellFounded c.M.mem) (h : Collapse c) : Prop :=
  ∀ x, RepresentsUB ZD (Window.wf c w wf) x ↔
    RepresentsUB (Collapse.zf c h) (Collapse.wf c wf h) x

/-- All the common-model data are constructed; conversely, any such
comparison identifies exactly the same universal Baire predicate. -/
theorem match_iff (wf : WellFounded c.M.mem) (k : FullMap c.M D)
    {u r g : D.Domain} (hr : Baire_d (kp_pair_l (ZF.modelsKP ZD)) u r)
    (hg : TopGamma (M:=D) u r g) :
    Nonempty (Match c w k r g) ↔ ∃ h : Collapse c, SameUB c w wf h := by
  constructor
  · rintro ⟨m⟩
    refine ⟨m.h,fun x => ?_⟩
    rw [represents_iff ZD (Window.wf c w wf) hr hg,
      represents_iff (Collapse.zf c m.h) (Collapse.wf c wf m.h) m.realH m.gammaH,
      canonical_of_common (Window.wf c w wf) (Collapse.wf c wf m.h) m.e m.f g m.ΓH m.collections]
  · rintro ⟨h,same⟩
    let E := Collapse.extension c h
    let ze := Collapse.zf c h
    let ord := Levy.poset Z h.levy
    obtain ⟨p,gp⟩ := h.generic.inhabited
    obtain ⟨l,ck,full,inj⟩ := check_map_l ord Z h.generic gp
    let a : FullMap c.M E := ⟨l,inj,full⟩
    have ground x := (gval_check_map_l ord Z h.generic gp l ck x (l x)).mpr rfl
    obtain ⟨v,hv,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l ze)
    obtain ⟨S,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP ze)) ze hv
    obtain ⟨Λ,ha⟩ := topGamma_exists ze v S
    obtain ⟨t,onto⟩ := c.count
    have cd : ∃ e : Nat → D.Domain, Function.Surjective e := extension_countable_l Z t onto
    have ce : ∃ e : Nat → E.Domain, Function.Surjective e := extension_countable_l Z t onto
    obtain ⟨B,zb,e,f,eq⟩ := common_outer ZD (Window.wf c w wf) cd ze (Collapse.wf c wf h) ce
    have gamma : e.map g = f.map Λ := (eq _ _).mpr (SG_set.ext fun x =>
      (represents_iff ZD _ hr hg x).symm.trans ((same x).trans (represents_iff ze _ hs ha x)))
    have re := real_image_of_gamma ZD ze zb.1 e f hg ha gamma
    exact ⟨⟨h,B,zb,e,f,a,ground,fun α _ =>
      FullMap.unique wf zb.1 (k.composed e) (a.composed f) α,v,S,Λ,hs,ha,re,gamma⟩⟩

/-- Name of the residual comparison task, separated from all
tower presentations and the quantifiers over R and Γ. -/
def MatchingUB : Prop :=
  ∀ (a : Context.{u}) (wf : WellFounded a.M.mem) (s : Window a),
    ∃ h : Collapse a, SameUB a s wf h

theorem MatchingUB.matching (m : MatchingUB.{u}) :
    ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (r g : (extension_l c.M
      (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c w a.e r g) :=
  fun a wf s b _ _ hr hg => (match_iff a s wf b.e hr hg).mpr (m a wf s)

end UltimateL.Sealing
