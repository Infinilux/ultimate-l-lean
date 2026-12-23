import UltimateL_WoodinGHReadyRootSpectrum

/-! The difference between the supremum of the individual first hits and
the first layer passing all OD-real tests. In particular this identifies
the *additional* persistence condition; it does not infer monotonicity. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhRootsBy (R S a : M.Domain) : Prop :=
  ∀ x, M.mem x R → Od_d x → ∃ b, (M.mem b a ∨ b = a) ∧ GhRootAt (M := M) S x b

def GhCommonRoot (R S a : M.Domain) : Prop :=
  ∀ x, M.mem x R → Od_d x → GhRootAt (M := M) S x a

def GhLeastAt (P : M.Domain → Prop) (a : M.Domain) : Prop :=
  P a ∧ ∀ b, M.mem b a → ¬ P b

include Z in
theorem gh_first_root_of_hit {S x a : M.Domain} (ha : GhRootAt (M := M) S x a) :
    ∃ b, (M.mem b a ∨ b = a) ∧ GhFirstRootAt (M := M) S x b := by
  by_cases low : ∃ b, M.mem b a ∧ GhRootAt (M := M) S x b
  · obtain ⟨c,ca,hc⟩ := low
    obtainₛ D,d := ⟪b ∈ a | ghRootAt_sat_l(S,x,b)⟫
    obtain ⟨b,bd,min⟩ := KP.mem_minimal_exists_d K ⟨c,(d c).mpr ⟨ca,hc⟩⟩
    obtain ⟨ba,hb⟩ := (d b).mp bd
    obtain ⟨_,lev,_⟩ := ha
    exact ⟨b,.inl ba,hb,fun i ib h => min i ((d i).mpr ⟨lev.1.transitive b ba i ib,h⟩) ib⟩
  exact ⟨a,.inr rfl,ha,fun i ia h => low ⟨i,ia,h⟩⟩

include Z in
theorem gh_roots_by_iff_first {R S a : M.Domain} (oa : M.IsOrdinal a) :
    GhRootsBy (M := M) R S a ↔
      ∀ x, M.mem x R → Od_d x → ∃ b, (M.mem b a ∨ b = a) ∧ GhFirstRootAt (M := M) S x b := by
  refine ⟨fun h x xr ox => ?_,fun h x xr ox => ?_⟩
  · obtain ⟨b,ba,hb⟩ := h x xr ox
    obtain ⟨c,cb,hc⟩ := gh_first_root_of_hit Z hb
    refine ⟨c,?_,hc⟩
    rcases ba with ba|rfl
    · exact .inl (cb.elim (oa.transitive b ba c) (fun eq => eq.symm ▸ ba))
    exact cb
  obtain ⟨b,ba,hb⟩ := h x xr ox
  exact ⟨b,ba,hb.1⟩

include Z in
theorem gh_roots_by_least_iff {R S m a : M.Domain}
    (least : GhLeastAt (M := M) (GhRootsBy (M := M) R S) m)
    (om : M.IsOrdinal m) (oa : M.IsOrdinal a) :
    GhRootsBy (M := M) R S a ↔ M.mem m a ∨ m = a := by
  constructor
  · intro ha
    rcases KP.ordinal_trichotomy_l K om oa with e|ma|am
    · exact .inr e
    · exact .inl ma
    exact (least.2 a am ha).elim
  rintro (ma|rfl)
  · intro x xr ox
    obtain ⟨b,bm,hb⟩ := least.1 x xr ox
    exact ⟨b,.inl (bm.elim (oa.transitive m ma b) (fun e => e.symm ▸ ma)),hb⟩
  exact least.1

set_option maxHeartbeats 2200000 in
/-- m is the supremum of the first roots, u the least simultaneous
positive answer. Both are true internal ordinals below Θ. -/
theorem gh_least_uniform_vs_pointwise {w R θ A S : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) :
    ∃ m u, M.mem m θ ∧ M.mem u θ ∧ (M.mem m u ∨ m = u) ∧
      GhLeastAt (M := M) (GhRootsBy (M := M) R S) m ∧
      GhLeastAt (M := M) (GhCommonRoot (M := M) R S) u ∧
      (∀ a, M.IsOrdinal a → ((M.mem m a ∨ m = a) ↔
        ∀ x, M.mem x R → Od_d x → ∃ b, (M.mem b a ∨ b = a) ∧ GhFirstRootAt (M := M) S x b)) ∧
      (m = u ↔ GhCommonRoot (M := M) R S m) := by
  obtain ⟨l,lt⟩ := (gh_theta_limit Z real th).2.1
  obtain ⟨b,T,_,_,bt,_,lev,tr,_,_,ok,answer⟩ := gh_ready_uniform_roots_cofinal Z real th ar seed all lt
  have common : GhCommonRoot (M := M) R S b := fun x xr ox => ⟨T,lev,tr,ok,(answer x xr).mpr ox⟩
  obtain ⟨P,p⟩ := gh_real_root_relation Z R θ S
  obtainₛ U,hu := ⟪a ∈ θ | ∀ x ∈ R, Od_d(x) → rd_entry0_sat_l(x,a,P)⟫
  have uni a : M.mem a U ↔ M.mem a θ ∧ GhCommonRoot (M := M) R S a := by
    refine (hu a).trans (and_congr_right fun at' => ⟨fun h x xr ox => ?_,fun h x xr ox => ?_⟩)
    · exact ((p x a).mp (h x xr ox)).2.2
    exact (p x a).mpr ⟨xr,at',h x xr ox⟩
  obtain ⟨u,us,umin⟩ := KP.mem_minimal_exists_d K ⟨b,(uni b).mpr ⟨bt,common⟩⟩
  obtain ⟨ut,uc⟩ := (uni u).mp us
  have lu : GhLeastAt (M := M) (GhCommonRoot (M := M) R S) u :=
    ⟨uc,fun a au h => umin a ((uni a).mpr ⟨th.1.transitive u ut a au,h⟩) au⟩
  obtainₛ D,d := ⟪a ∈ θ | ∀ x ∈ R, Od_d(x) → ∃ c, (c ∈ a ∨ c = a) ∧ rd_entry0_sat_l(x,c,P)⟫
  have first a : M.mem a D ↔ M.mem a θ ∧ GhRootsBy (M := M) R S a := by
    refine (d a).trans (and_congr_right fun at' => ⟨fun h x xr ox => ?_,fun h x xr ox => ?_⟩)
    · obtain ⟨c,ca,hc⟩ := h x xr ox
      exact ⟨c,ca,((p x c).mp hc).2.2⟩
    obtain ⟨c,ca,hc⟩ := h x xr ox
    exact ⟨c,ca,(p x c).mpr ⟨xr,ca.elim (th.1.transitive a at' c) (fun e => e.symm ▸ at'),hc⟩⟩
  have ub : GhRootsBy (M := M) R S u := fun x xr ox => ⟨u,.inr rfl,uc x xr ox⟩
  obtain ⟨m,md,mmin⟩ := KP.mem_minimal_exists_d K ⟨u,(first u).mpr ⟨ut,ub⟩⟩
  obtain ⟨mt,mc⟩ := (first m).mp md
  have lm : GhLeastAt (M := M) (GhRootsBy (M := M) R S) m :=
    ⟨mc,fun a am h => mmin a ((first a).mpr ⟨th.1.transitive m mt a am,h⟩) am⟩
  have le := (gh_roots_by_least_iff Z lm (th.1.mem mt) (th.1.mem ut)).mp ub
  refine ⟨m,u,mt,ut,le,lm,lu,fun a oa =>
    (gh_roots_by_least_iff Z lm (th.1.mem mt) oa).symm.trans (gh_roots_by_iff_first Z oa),?_⟩
  exact ⟨fun eq => eq.symm ▸ uc,fun h => le.resolve_left (fun mu => lu.2 m mu h)⟩

theorem gh_pointwise_sup_below_iff {w R κ S m : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ)
    (om : M.IsOrdinal m) (least : GhLeastAt (M := M) (GhRootsBy (M := M) R S) m) :
    M.mem m κ ↔ ∀ x, M.mem x R → Od_d x → ∃ b, M.mem b κ ∧ GhRootAt (M := M) S x b := by
  have ok := reg.isCardinal.1
  constructor
  · intro mk x xr ox
    obtain ⟨b,bm,hb⟩ := least.1 x xr ox
    exact ⟨b,bm.elim (ok.transitive m mk b) (fun e => e.symm ▸ mk),hb⟩
  intro each
  obtain ⟨τ,tk,bound⟩ := gh_first_roots_bounded Z real ad dc reg wk S
  have byτ : GhRootsBy (M := M) R S τ := by
    intro x xr ox
    obtain ⟨b,bt,hb⟩ := bound x xr ox (each x xr ox)
    exact ⟨b,.inl bt,hb.1⟩
  exact ((gh_roots_by_least_iff Z least om (ok.mem tk)).mp byτ).elim
    (ok.transitive τ tk m) (fun e => e.symm ▸ tk)

#print axioms gh_least_uniform_vs_pointwise
#print axioms gh_pointwise_sup_below_iff
end UltimateL.Intro.RankMarker
