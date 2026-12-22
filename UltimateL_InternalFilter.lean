import UltimateL_SideGenericSet
import UltimateL_CaptureInternalDcl
import UltimateL_CaptureCofinal

/-!
# Claim 2.17.3 without an external ω-standardness assumption

The old order is the one on the internally named side forcing. The
hull of two of its members still belongs to this same forcing by the
internal graph-hull theorem. Coverage of this hull by the generic union
uses only the external finite-parameter definition of each element.
-/

namespace UltimateL.FilterRecovery
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    (C : M.Models ZFC) {k : Kind} {ω δ A P R θ W X Y J U : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}
    {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


variable (order : ∀ X Y, Entry_d M X Y R ↔
      M.mem X P ∧ M.mem Y P ∧ EndExt M δ (V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))) X Y)
    (gen : Generic_d M P R P K)

include C order gen


theorem internal_recover (hw : M.IsOmega ω) (wa : M.mem ω A)
    (ne : ∀ Y, M.mem Y P → ∃ t, M.mem t Y)
    (win : ∀ X, M.mem X P → Windows M X A A)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (p : NamedPoset I k ω δ θ A r names W P R) (Y : M.Domain) :
    K Y ↔ M.mem Y P ∧ (∀ z, M.mem z Y → unionK M K z) ∧
      (∀ z, Low M δ (V_d I) Y z → unionK M K z → M.mem z Y) := by
  constructor
  · exact fun h => ⟨(gen.proper Y h).1, generic_trace C order gen h⟩
  rintro ⟨yp, yu, low⟩
  apply compatible_mem Z gen
    (fun p hp => (order p p).mpr ⟨hp, hp, EndExt.refl _ _ _ _⟩) yp
  intro X xk
  have xp := (gen.proper X xk).1
  have hy := p.sound Z yp
  have pair : PairClosed M Y :=
    pairClosedTrace Z p.rank p.limit (v_transitive_l I p.rank) (Sub.refl M A) hy.1
      (fun y => ⟨fun h => ⟨h,hy.1.1 y h⟩,And.left⟩)
  obtain ⟨U,L,un,hull,xl,yl,hl⟩ := internal_graph_hull C hw wa above card p.rank p.limit p.coded
    p.well ((p.carrier X).mp xp) hy.2.2 hy.1.1 (ne _ yp) pair (win X xp)
  have lu := seed_in_union C order gen p xk yu un hull
  have lp := (p.carrier L).mpr hl
  have lx := (order L X).mpr ⟨lp, xp, xl,
    fun z h hz => (generic_trace C order gen xk).2 z h (lu z hz)⟩
  have ly := (order L Y).mpr ⟨lp, yp, yl, fun z h hz => low z h (lu z hz)⟩
  exact ⟨L, ⟨lp, fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ lp), lx⟩, ly⟩

/-- Equivalent bounded formula. This avoids computing a rank in a
different extension: it only tests membership and the *old* order graph. -/
theorem internal_bounded (hw : M.IsOmega ω) (wa : M.mem ω A)
    (ne : ∀ Y, M.mem Y P → ∃ t, M.mem t Y)
    (win : ∀ X, M.mem X P → Windows M X A A)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (p : NamedPoset I k ω δ θ A r names W P R) (Y : M.Domain) :
    K Y ↔ M.mem Y P ∧ (∀ z, M.mem z Y → unionK M K z) ∧
      ∀ z, unionK M K z → ∃ L, M.mem L P ∧ Entry_d M L Y R ∧ M.mem z L := by
  constructor
  · intro yk
    refine ⟨(gen.proper _ yk).1, (generic_trace C order gen yk).1, ?_⟩
    rintro z ⟨X, xk, zx⟩
    obtain ⟨L, lk, lx, ly⟩ := gen.directed X Y xk yk
    exact ⟨L, (gen.proper _ lk).1, ly, ((order L X).mp lx).2.2.1 _ zx⟩
  · rintro ⟨yp, yu, covers⟩
    refine (internal_recover C order gen hw wa ne win above card p Y).mpr ⟨yp, yu, ?_⟩
    intro z low zu
    obtain ⟨L, _, ly, zl⟩ := covers z zu
    exact ((order L Y).mp ly).2.2.2 _ low zl

end UltimateL.FilterRecovery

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


variable (C : M.Models ZFC) {k : Kind} {ω δ A θ W : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- In particular take B to be the collapsed-model extension and N
a common outer universe containing it and the ground extension. -/
theorem internal_recover_in_target (n : N.Models KP) (b : B.Models ZF)
    (gen : Generic_d M P R P K) (hw : M.IsOmega ω) (wa : M.mem ω A)
    (ne : ∀ Y, M.mem Y P → ∃ t, M.mem t Y)
    (win : ∀ X, M.mem X P → Windows M X A A)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (p : NamedPoset I k ω δ θ A r names W P R)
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
      (internal_bounded C p.graph gen hw wa ne win above card p Y).symm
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
theorem internal_poset_in_window {a : Parameters M} (data : a.RankData I)
    (carrier : ∀ L, M.mem L P → a.LowCond I L) (rel : M.IsSetRelationOn I R P) :
    M.mem P a.thetaRank ∧ M.mem R a.thetaRank := by
  have low := ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove
  obtain ⟨Q, power⟩ := ZF.exists_powerSet Z a.low
  have pq : M.MemberSubset P Q := fun L hl => (power L).mpr (carrier L hl).1.1
  have pv := v_subset_mem_l I data.middleRank
    (v_power_mem_l I data.middleRank data.thetaRegular.isLimitOrdinal low power) pq
  refine ⟨pv, v_relation_mem_l I data.middleRank data.thetaRegular.isLimitOrdinal pv ?_⟩
  intro t ht
  obtain ⟨x, y, xy⟩ := rel.1 t ht
  obtain ⟨xp, yp⟩ := rel.2 _ _ ⟨t, xy, ht⟩
  exact ⟨x, xp, y, yp, xy⟩

/-- Claim 2.17.3, the H-membership step in both tower cases. The
hypothesis about V_Θ is the preceding ultrapower computation. -/
theorem internal_side_generic_in_target (n : N.Models KP) (b : B.Models ZF)
    {a : Parameters M} (data : a.RankData I)
    (p : a.Lower I W P R) (gen : Generic_d M P R P K)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    (j : B.Domain → N.Domain) (ij : Function.Injective j)
    (fj : ∀ x y, N.mem y (j x) ↔ ∃ t, B.mem t x ∧ j t = y)
    (rank : ∀ x, M.mem x a.thetaRank → ∃ t, j t = e x)
    {U' : B.Domain} (hu : RealizesUnion M N e K (j U')) :
    ∃ H : B.Domain, ∀ x, N.mem x (j H) ↔ ∃ Y, K Y ∧ e Y = x := by
  have carrier (L) : M.mem L P → a.LowCond I L := p.sound Z
  obtain ⟨pv, rv⟩ := internal_poset_in_window C data carrier p.relation
  obtain ⟨_, hp⟩ := rank _ pv
  obtain ⟨_, hr⟩ := rank _ rv
  have wa : M.mem a.omega a.low :=
    ZF.v_ordinal_mem_l I Z data.lowRank
      ((v_ordinal_l I data.lowRank).transitive _ (data.delta_low Z) _ data.above)
  have ne (Y) (hy : M.mem Y P) : ∃ t, M.mem t Y :=
    ⟨a.delta,(carrier Y hy).2.1 _ (by simp [Parameters.lowNames])⟩
  have win (X) (hx : M.mem X P) : Windows M X a.low a.low := by
    have d1 := data.lamSucc.1.1.transitive _ data.lamSucc.2.1 _ data.deltaLam
    have d2 := data.lamSuccSucc.1.1.transitive _ data.lamSuccSucc.2.1 _ d1
    have w2 := data.lamSuccSucc.1.1.transitive _ d2 _ data.above
    have hw := data.towerData.omega
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
      ⟨data.lamSuccSucc.1, ZF.exists_inclusionInjection Z I
        (data.lamSuccSucc.1.1.transitive _ w2)⟩
    exact limit_windows Z data.lowRank (omega_cofinal_internal I Z hw
      (v_transitive_l I data.lowRank) (carrier X hx).1 (Sub.refl M a.low) (.inl rfl)
      lim data.lowSum data.lowRank)
  exact internal_recover_in_target C n b gen data.towerData.omega wa ne win data.above
    data.regular.isCardinal p e inj full j ij fj hp hr hu

end UltimateL.FilterRecovery
