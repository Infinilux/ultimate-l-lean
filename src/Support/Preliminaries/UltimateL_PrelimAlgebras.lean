import UltimateL_PrelimMeasure
import UltimateL_PrelimCollapse
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.OrderType

/-!
# The two named algebras of Notation 2.3

Separate the actual object parameters from the hypotheses under which they
are used. Only the restrictions of the global order to these rank segments
are needed. The proof of projection below does not address the Skolem-hull
lifting part of Lemma 2.6.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {r : M.Domain → M.Domain → Prop} {A X Y D p b : M.Domain}

/-- An elementary model containing a Kuratowski pair contains its first
coordinate. The formula picks the unique common member of all its members.
In particular we do not assume the submodel X is transitive. -/
theorem Elem.kpair_left (h : Elem M r A X) (tr : M.TransitiveSet A)
    (hp : M.mem p X) (pair : KPair_d M p D b) : M.mem D X := by
  obtain ⟨s, t, hs, ht, hp'⟩ := pair
  have pa := h.1 p hp
  have sp := (hp' s).mpr (Or.inl rfl)
  have sa := tr p pa s sp
  have da := tr s sa D ((hs D).mpr rfl)
  let φ : Form 2 := .neg (.ex (.conj (.mem 0 2) (.neg (.mem 1 0))))
  let v : Fin 1 → M.Domain := fun _ => p
  have read (u : M.Domain) :
      Sat M r A φ (push u v) ↔ ¬ ∃ w, M.mem w A ∧ M.mem w p ∧ ¬ M.mem u w := by
    simp only [φ, Sat]
    rfl
  have witness : Sat M r A φ (push D v) := by
    apply (read D).mpr
    rintro ⟨w, _, hw, miss⟩
    rcases (hp' w).mp hw with rfl | rfl
    · exact miss ((hs D).mpr rfl)
    · exact miss ((ht D).mpr (Or.inl rfl))
  obtain ⟨u, hu, spec⟩ :=
    (tarskiVaught M r A X h.1).mp h φ v (fun _ => hp) ⟨D, da, witness⟩
  have us : M.mem u s := Classical.byContradiction fun hn =>
    (read u).mp spec ⟨s, sa, sp, hn⟩
  exact (hs u).mp us ▸ hu

/-- Individual parameters and the two carrier sets. -/
structure Parameters (M : Structure.{u}) where
  kind : Kind
  omega : M.Domain
  kappa : M.Domain
  delta : M.Domain
  lam : M.Domain
  lamPlus : M.Domain
  lamPlusPlus : M.Domain
  theta : M.Domain
  lowHeight : M.Domain
  highHeight : M.Domain
  towerRank : M.Domain
  thetaRank : M.Domain
  low : M.Domain
  high : M.Domain
  relation : M.Domain → M.Domain → Prop
  lowCode : M.Domain
  p : M.Domain
  tower : M.Domain
  towerOrder : M.Domain
  f : M.Domain
  smallPower : M.Domain
  measure : M.Domain

/-- The upper window needs to bound the ranks of fewer than δ
objects, not of all sets of size below Θ. In particular cf(Θ) = δ
is allowed; no assertion about the theory of V_Θ is included. -/
structure WindowCard (I : 𝒞.Interpretation M) (δ θ : M.Domain) : Prop where
  isCardinal : M.IsCardinal I θ
  isLimitOrdinal : M.IsLimitOrdinal θ
  bound : ∃ ν, M.IsCofinality I ν θ ∧ M.MemberSubset δ ν

theorem WindowCard.of_regular {δ θ : M.Domain}
    (reg : M.IsRegularCardinal I θ) (lt : M.mem δ θ) : WindowCard I δ θ :=
  ⟨reg.isCardinal,reg.isLimitOrdinal,θ,reg,reg.isCardinal.1.transitive _ lt⟩

theorem WindowCard.of_cofinality {δ θ : M.Domain}
    (card : M.IsCardinal I θ) (cf : M.IsCofinality I δ θ) : WindowCard I δ θ := by
  obtain ⟨_,enum⟩ := cf.hasCofinalSequence
  exact ⟨card,enum.isLimitOrdinal,δ,cf,fun _ h => h⟩

namespace Parameters

variable (a : Parameters M)

/-- (κ, δ, λ, p, P, f). -/
def lowNames : List M.Domain := [a.kappa, a.delta, a.lam, a.p, a.tower, a.f]

/-- (A*, κ, δ, λ, p, P, Θ, P_δ(V_Θ), 𝒰, f). -/
def highNames : List M.Domain :=
  [a.lowCode, a.kappa, a.delta, a.lam, a.p, a.tower, a.theta, a.smallPower, a.measure, a.f]

def LowCond (I : 𝒞.Interpretation M) (X : M.Domain) : Prop :=
  XCond I a.kind a.omega a.delta a.relation a.low a.lowNames X

def HighCond (I : 𝒞.Interpretation M) (X : M.Domain) : Prop :=
  XCond I a.kind a.omega a.delta a.relation a.high a.highNames X

/-- Only the first projection of the named code is needed in the trace
argument. The rest of the code is not used to justify any interpretation. -/
structure RankData (I : 𝒞.Interpretation M) : Prop where
  towerData : Tower I a.kind a.omega a.delta a.towerRank a.tower a.towerOrder
  above : M.mem a.omega a.delta
  regular : M.IsRegularCardinal I a.delta
  deltaLam : M.mem a.delta a.lam
  lamSucc : M.IsCardinalSuccessor I a.lamPlus a.lam
  lamSuccSucc : M.IsCardinalSuccessor I a.lamPlusPlus a.lamPlus
  lowSum : M.IsOrdinalAddition I a.lowHeight a.lamPlusPlus a.omega
  thetaAbove : M.mem a.lowHeight a.theta
  thetaRegular : WindowCard I a.delta a.theta
  highSum : M.IsOrdinalAddition I a.highHeight a.theta a.omega
  lowRank : V_d I a.lowHeight a.low
  middleRank : V_d I a.theta a.thetaRank
  highRank : V_d I a.highHeight a.high
  lowFirst : ∃ rest, KPair_d M a.lowCode a.low rest
  lowInside : ∀ x, x ∈ a.lowNames → M.mem x a.low

/-- The tower and ultrafilter here are hypotheses, not consequences of a
formalized supercompactness theorem. -/
structure Data (I : 𝒞.Interpretation M) : Prop extends a.RankData I where
  highInside : ∀ x, x ∈ a.highNames → M.mem x a.high
  condition : M.mem a.p a.tower
  measureData : FineNormal I a.delta a.thetaRank a.smallPower a.measure
  orderRestriction : ∃ R, M.IsSetCodedWellOrder I R a.high ∧
    ∀ x, M.mem x a.high → ∀ y, M.mem y a.high → (a.relation x y ↔ M.PairMember I x y R)

theorem names_sub (x : M.Domain) (hx : x ∈ a.lowNames) : x ∈ a.highNames := by
  simp only [lowNames, highNames, List.mem_cons, List.not_mem_nil] at *
  rcases hx with h | h | h | h | h | h | h <;> simp [h]

variable {a}

theorem RankData.delta_low (h : a.RankData I) (zf : M.Models ZF) :
    M.mem a.delta a.lowHeight := by
  have d1 := h.lamSucc.1.1.transitive _ h.lamSucc.2.1 _ h.deltaLam
  have d2 := h.lamSuccSucc.1.1.transitive _ h.lamSuccSucc.2.1 _ d1
  exact ZF.ordinalAddition_left_member_mem_value zf I h.lamSuccSucc.1.1
    (h.towerData.omega.isOrdinal (ZF.modelsKP zf)) d2 h.lowSum

theorem RankData.low_high (h : a.RankData I) (zf : M.Models ZF) :
    M.mem a.lowHeight a.highHeight :=
  ZF.ordinalAddition_left_member_mem_value zf I h.thetaRegular.isCardinal.1
    (h.towerData.omega.isOrdinal (ZF.modelsKP zf)) h.thetaAbove h.highSum

theorem RankData.low_sub (h : a.RankData I) (zf : M.Models ZF) : Sub M a.low a.high :=
  (v_transitive_l I h.highRank).memberSubset
    (ZF.v_mem_l I zf h.lowRank h.highRank (h.low_high zf))

theorem RankData.delta_sub (h : a.RankData I) (zf : M.Models ZF) : Sub M a.delta a.low :=
  (v_transitive_l I h.lowRank).memberSubset (ZF.v_ordinal_mem_l I zf h.lowRank (h.delta_low zf))

theorem RankData.window_sub (h : a.RankData I) (zf : M.Models ZF) {x}
    (hl : Low M a.delta (V_d I) X x) : M.mem x a.low := by
  obtain ⟨β, _, hb, U, vu, hx⟩ := hl
  have bl := (v_ordinal_l I h.lowRank).transitive _ (h.delta_low zf) β hb
  exact v_transitive_l I h.lowRank U (ZF.v_mem_l I zf vu h.lowRank bl) x hx

theorem HighCond.named_low (hx : a.HighCond I X) (h : a.RankData I) :
    M.mem a.low X := by
  obtain ⟨rest, hpair⟩ := h.lowFirst
  exact hx.1.kpair_left (v_transitive_l I h.highRank)
    (hx.2.1 a.lowCode (by simp [highNames])) hpair

/-- Restriction to the smaller named algebra gives a genuine small condition,
not just a subset of the smaller carrier. -/
theorem HighCond.project (hx : a.HighCond I X) (h : a.RankData I) (zf : M.Models ZF)
    {T} (tr : Trace M X a.low T) : a.LowCond I T :=
  XCond.project hx zf (h.low_sub zf) (hx.named_low h) a.names_sub h.lowInside tr

/-- The projection has a unique value; it preserves the actual cutoff. -/
theorem HighCond.project_exists (hx : a.HighCond I X) (h : a.RankData I)
    (zf : M.Models ZF) :
    ∃ T, Trace M X a.low T ∧ a.LowCond I T ∧
      (∀ U, Trace M X a.low U → T = U) ∧
      (∀ d, IsCut M a.delta X d → IsCut M a.delta T d) := by
  obtain ⟨T, t⟩ := KP.intersection_exists_d (ZF.modelsKP zf) X a.low
  exact ⟨T, t, hx.project h zf t, fun _ u => Trace.unique t u zf.1,
    fun _ cut => cut.trace t (h.delta_sub zf)⟩

/-- Once inclusion is known, checking end extension on the two low traces
is both necessary and sufficient. -/
theorem RankData.endExt_iff (h : a.RankData I) (zf : M.Models ZF)
    {T U} (tx : Trace M X a.low T) (ty : Trace M Y a.low U) :
    EndExt M a.delta (V_d I) Y X ↔ Sub M X Y ∧ EndExt M a.delta (V_d I) U T :=
  ⟨fun e => ⟨e.1, e.restrict tx ty⟩,
    fun e => e.2.of_restrict tx ty e.1 (h.delta_sub zf) (fun _ hl => h.window_sub zf hl)⟩

/-- The trace of a high approximation can be collapsed by genuine internal
graphs; no transitivity hypothesis about that approximation is added. -/
theorem HighCond.project_collapse (hx : a.HighCond I X) (h : a.RankData I)
    (zf : M.Models ZF) {T} (t : Trace M X a.low T) :
    ∃ B π σ, Collapse M T B π σ :=
  (hx.project h zf t).1.collapse zf (v_transitive_l I h.lowRank)

end Parameters
end UltimateL.Prelim
