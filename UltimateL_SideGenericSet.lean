import UltimateL_FilterRecovery

/-!
# Defining H *in* a second transitive universe (Claim 2.17.3)

Let e and j be the inclusions of the ground and of the target model in
a common outer universe N. Once the old side poset P, order R and union U
are in the target, bounded absoluteness and actual separation in the
target suffice to put H there. Neither e nor j need be elementary.
-/
namespace UltimateL.FilterRecovery
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {B : Structure.{w}}
  {P R U X Y : M.Domain} {K : M.Domain → Prop}

/-- The actual bounded predicate for membership in H, interpreted in a
single model. It does not use satisfaction, rank, nor elementary hulls. -/
def Criterion (M : Structure.{u}) (P R U Y : M.Domain) : Prop :=
  M.mem Y P ∧ M.MemberSubset Y U ∧
    ∀ z, M.mem z U → ∃ L, M.mem L P ∧ Entry_d M L Y R ∧ M.mem z L

theorem criterion_set (zf : M.Models ZF) (P R U : M.Domain) :
    ∃ H, ∀ Y, M.mem Y H ↔ Criterion M P R U Y := by
  obtainₛ H, read := ⟪Y ∈ P | Y ⊆ U ∧ ∀ z ∈ U, ∃ L ∈ P, entry_sat_l(L,Y,R) ∧ z ∈ L⟫
  exact ⟨H, read⟩

section Inclusion
variable (m : M.Models KP) (n : N.Models KP)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include m n inj full

theorem entry_map :
    Entry_d N (e X) (e Y) (e R) ↔ Entry_d M X Y R := by
  constructor
  · rintro ⟨q, pair, h⟩
    obtain ⟨p, hp⟩ := (kp_pair_l m).total X Y
    have eq := kpair_unique_l N n.1 pair (image_kpair_l e full hp)
    exact ⟨p, hp, (image_member_l e inj full).mp (eq ▸ h)⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨e p, image_kpair_l e full hp, (image_member_l e inj full).mpr h⟩

theorem criterion_map :
    Criterion N (e P) (e R) (e U) (e Y) ↔ Criterion M P R U Y := by
  unfold Criterion
  rw [image_member_l e inj full, image_subset_iff_l e inj full]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h z hz
    obtain ⟨W, hw, wy, zw⟩ := h (e z) ((image_member_l e inj full).mpr hz)
    obtain ⟨L, hl, rfl⟩ := (full P W).mp hw
    exact ⟨L, hl, (entry_map m n e inj full).mp wy, (image_member_l e inj full).mp zw⟩
  · intro zf z hz
    obtain ⟨x, hx, rfl⟩ := (full U z).mp hz
    obtain ⟨L, hl, wy, zw⟩ := zf x hx
    exact ⟨e L, (image_member_l e inj full).mpr hl, (entry_map m n e inj full).mpr wy,
      (image_member_l e inj full).mpr zw⟩

/-- The union is a new object, not in general a check name. -/
theorem criterion_union {U' : N.Domain} (hu : RealizesUnion M N e K U') :
    Criterion N (e P) (e R) U' (e Y) ↔
      M.mem Y P ∧ (∀ z, M.mem z Y → unionK M K z) ∧
      ∀ z, unionK M K z → ∃ L, M.mem L P ∧ Entry_d M L Y R ∧ M.mem z L := by
  unfold Criterion
  rw [image_member_l e inj full]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro sub z hz
      obtain ⟨x, xu, eq⟩ := (hu _).mp (sub (e z) ((image_member_l e inj full).mpr hz))
      exact inj eq ▸ xu
    · intro sub z hz
      obtain ⟨x, hx, rfl⟩ := (full Y z).mp hz
      exact (hu _).mpr ⟨x, sub x hx, rfl⟩
  · constructor
    · intro h z hz
      obtain ⟨W, hw, wy, zw⟩ := h (e z) ((hu _).mpr ⟨z, hz, rfl⟩)
      obtain ⟨L, hl, rfl⟩ := (full P W).mp hw
      exact ⟨L, hl, (entry_map m n e inj full).mp wy, (image_member_l e inj full).mp zw⟩
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := (hu _).mp hz
      obtain ⟨L, hl, wy, zw⟩ := h x hx
      exact ⟨e L, (image_member_l e inj full).mpr hl, (entry_map m n e inj full).mpr wy,
        (image_member_l e inj full).mpr zw⟩

end Inclusion

variable (C : M.Models ZFC) {k : Kind} {ω δ A D T G : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- In particular take B to be the collapsed-model extension and N
a common outer universe containing it and the ground extension. -/
theorem recover_in_target (n : N.Models KP) (b : B.Models ZF)
    (order : ∀ X Y, Entry_d M X Y R ↔ M.mem X P ∧ M.mem Y P ∧ EndExt M δ (V_d I) X Y)
    (gen : Generic_d M P R P K) (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (carrier : ∀ L, M.mem L P ↔ XCond I k ω δ r A names L)
    (sk : SkolemGraph I ω A D T G r)
    (closed : ∀ L, M.mem L P → Fc_closed_d I ω T G L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (j : B.Domain → N.Domain) (ij : Function.Injective j)
    (fj : ∀ a y, N.mem y (j a) ↔ ∃ t, B.mem t a ∧ j t = y)
    {P' R' U' : B.Domain} (hp : j P' = e P) (hr : j R' = e R)
    (hu : RealizesUnion M N e K (j U')) :
    ∃ H : B.Domain, ∀ x, N.mem x (j H) ↔ ∃ Y, K Y ∧ e Y = x := by
  obtain ⟨H, read⟩ := criterion_set b P' R' U'
  have same (Y : M.Domain) : Criterion N (e P) (e R) (j U') (e Y) ↔ K Y :=
    (criterion_union (ZF.modelsKP Z) n e inj full hu).trans
      (bounded C order gen hw std above card carrier sk closed Y).symm
  refine ⟨H, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (fj H x).mp hx
    have h := (criterion_map (ZF.modelsKP b) n j ij fj).mpr ((read y).mp hy)
    rw [hp, hr] at h
    obtain ⟨Y, _, eq⟩ := (full P _).mp h.1
    exact ⟨Y, (same Y).mp (eq.symm ▸ h), eq⟩
  · rintro ⟨Y, ky, rfl⟩
    have h := (same Y).mpr ky
    rw [← hp, ← hr] at h
    obtain ⟨y, _, eq⟩ := (fj P' _).mp h.1
    have c : Criterion N (j P') (j R') (j U') (j y) := eq.symm ▸ h
    exact (fj H _).mpr ⟨y, (read _).mpr ((criterion_map (ZF.modelsKP b) n j ij fj).mp c), eq⟩

/-- Both parameters needed in the bounded definition are old sets of
rank < Θ. This uses the *low* algebra, not the larger side forcing. -/
theorem poset_in_window {a : Parameters M} (data : a.RankData I)
    (carrier : ∀ L, M.mem L P ↔ a.LowCond I L) (rel : M.IsSetRelationOn I R P) :
    M.mem P a.thetaRank ∧ M.mem R a.thetaRank := by
  have low := ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove
  obtain ⟨Q, power⟩ := ZF.exists_powerSet Z a.low
  have pq : M.MemberSubset P Q := fun L hl => (power L).mpr ((carrier L).mp hl).1.1
  have pv := v_subset_mem_l I data.middleRank
    (v_power_mem_l I data.middleRank data.thetaRegular.isLimitOrdinal low power) pq
  refine ⟨pv, v_relation_mem_l I data.middleRank data.thetaRegular.isLimitOrdinal pv ?_⟩
  intro t ht
  obtain ⟨x, y, xy⟩ := rel.1 t ht
  obtain ⟨xp, yp⟩ := rel.2 _ _ ⟨t, xy, ht⟩
  exact ⟨x, xp, y, yp, xy⟩

/-- Claim 2.17.3, the H-membership step in both tower cases. The
hypothesis about V_Θ is the preceding ultrapower computation. -/
theorem side_generic_in_target (n : N.Models KP) (b : B.Models ZF)
    {a : Parameters M} (data : a.RankData I) (std : Omega_std_d a.omega)
    (carrier : ∀ L, M.mem L P ↔ a.LowCond I L)
    (order : ∀ X Y, Entry_d M X Y R ↔ M.mem X P ∧ M.mem Y P ∧
      EndExt M a.delta (V_d I) X Y)
    (rel : M.IsSetRelationOn I R P) (gen : Generic_d M P R P K)
    (sk : SkolemGraph I a.omega a.low D T G a.relation)
    (closed : ∀ L, M.mem L P → Fc_closed_d I a.omega T G L)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    (j : B.Domain → N.Domain) (ij : Function.Injective j)
    (fj : ∀ x y, N.mem y (j x) ↔ ∃ t, B.mem t x ∧ j t = y)
    (rank : ∀ x, M.mem x a.thetaRank → ∃ t, j t = e x)
    {U' : B.Domain} (hu : RealizesUnion M N e K (j U')) :
    ∃ H : B.Domain, ∀ x, N.mem x (j H) ↔ ∃ Y, K Y ∧ e Y = x := by
  obtain ⟨pv, rv⟩ := poset_in_window C data carrier rel
  obtain ⟨_, hp⟩ := rank _ pv
  obtain ⟨_, hr⟩ := rank _ rv
  exact recover_in_target C n b order gen data.towerData.omega std data.above
    data.regular.isCardinal carrier sk closed e inj full j ij fj hp hr hu

end UltimateL.FilterRecovery
