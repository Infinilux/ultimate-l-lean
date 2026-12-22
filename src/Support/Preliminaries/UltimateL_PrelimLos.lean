import UltimateL_PrelimZFC
import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.Stationary.CountableMeet

/-!
# Poveda §2.1: the truth set of a tower representative

Both tower carriers use the same proof. All sets and restrictions are
formed in the given ZFC structure. The argument applies to every closed
one-place formula in the YesMetaZFC project language. Turning the paper's
modal formula into such a code and identifying the quotient with its
well-founded collapse are separate obligations; this file does not assume
or prove Theorem 2.1.
-/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {k : Kind} {ω δ V P R : M.Domain} {G : M.Domain → Prop}
/-- A subset of an old condition supported on the old domain belongs to
the generic iff it contains all traces of some generic strengthening.
The forward support hypothesis matters: a subset with a smaller union
may itself be a condition of the tower at a different support. -/
theorem Tower.trace_generic_iff (t : Tower I k ω δ V P R) (zf : M.Models ZF)
    (g : Generic_d M P R P G) {p X B : M.Domain} (hp : G p)
    (ux : M.IsUnionOf X p) (sub : M.MemberSubset B p) :
    G B ∧ M.IsUnionOf X B ↔
      ∃ q, G q ∧ Ft_le_d (M := M) q p ∧
        ∀ z, M.mem z q → ∃ b, M.mem b B ∧ Sp_inter_d X z b := by
  constructor
  · rintro ⟨hb, ub⟩
    have cap (z) (hz : M.mem z B) : Sp_inter_d X z z :=
      fun x => ⟨fun hx => ⟨hx, (ub x).mpr ⟨z, hz, hx⟩⟩, And.left⟩
    exact ⟨B, hb, ⟨X, X, ub, ux, fun _ h => h, fun z hz => ⟨z, sub z hz, cap z hz⟩⟩,
      fun z hz => ⟨z, hz, cap z hz⟩⟩
  · rintro ⟨q, hq, le, ok⟩
    have hpP := (g.proper p hp).1
    have hqP := (g.proper q hq).1
    obtain ⟨_, Y, _, uy, stat⟩ := t.carrier.refines.valid q hqP
    have xy := (ft_le_read_l zf.1 uy ux le).1
    obtain ⟨C, hc⟩ := sp_trace_exists_l I zf X q
    obtain ⟨S, hs⟩ := ZF.fseq_space_exists_l I zf t.omega X
    have pos := fs_trace_stationary_l I zf t.omega stat xy hs hc
    have cb : M.MemberSubset C B := by
      intro c h
      obtain ⟨z, hz, iz⟩ := (hc c).mp h
      obtain ⟨b, hb, ib⟩ := ok z hz
      exact (iz.unique_l zf.1 ib).symm ▸ hb
    have pb := pos.mono_l I cb (fun b hb x hx => (ux x).mpr ⟨b, sub b hb, hx⟩)
    have ub := pb.union_l I zf t.omega
    have hBP := t.carrier.refines.subset p B hpP sub
      (ft_stationary_refine_l I zf t.omega t.rank (t.carrier.refines.valid p hpP) ux sub pb).1
    exact ⟨g.upward q B hq hBP ((t.graph q B).mpr ⟨hqP, hBP, Y, X, uy, ub, xy, ok⟩), ub⟩

open YesMetaZFC.SetTheory.Internal

/-- A closed one-place formula in the project language, evaluated at x. -/
def At (M : Structure.{u}) (φ : Formula 1 1) (x : M.Domain) : Prop :=
  Formula.satisfies (⟨fun _ => x, fun _ => x⟩ : Env M 1) φ

/-- Exact right-hand set of §2.1 (2), still parametrized by the chosen
first-order formula. It uses the original graph, not evaluation at a
point on an enlarged support. -/
def TruthSet (f : Ft_rep_m I G) (φ : Formula 1 1) (B : M.Domain) : Prop :=
  ∀ t, M.mem t B ↔ M.mem t f.condition ∧
    ∃ x, M.PairMember I t x f.graph ∧ At M φ x

variable (zfc : M.Models ZFC)
local notation "ZF₀" => ZFC.models_zf_l zfc
local notation "KP₀" => ZF.modelsKP ZF₀
local notation "I₀" => kp_pair_l KP₀

/-- Pull evaluation back from a trace to its original argument. -/
theorem point_trace (f : Ft_rep_m I₀ G) {φ : Formula 1 1} (hc : φ.FreeClosed)
    {z t : M.Domain} (ht : M.mem t f.condition) (cap : Sp_inter_d f.support z t) :
    Ft_point_d KP₀ (source_core_l φ) (fun _ => f) f.condition z ↔
    ∃ x, M.PairMember I₀ t x f.graph ∧ At M φ x := by
  have read x : Ft_eval_d I₀ f z x ↔ M.PairMember I₀ t x f.graph :=
    (f.eval_trace_l I₀ (fun _ h => h) cap).trans (f.eval_at_l I₀ ZF₀.1 ht)
  have decode x (hx : M.PairMember I₀ t x f.graph) :
      Ft_point_d KP₀ (source_core_l φ) (fun _ => f) f.condition z ↔ At M φ x := by
    apply (ft_point_decode_l ZF₀ (source_core_l φ) (fun _ => f) f.condition z
      (fun _ => x) (fun _ => (read x).mpr hx)).trans
    apply (pure_closed_env_l (source_core_l φ) (source_core_closed_l φ hc)
      (ρ := (⟨fun _ => x, fun _ => f.condition⟩ : Env M 1))
      (η := (⟨fun _ => x, fun _ => x⟩ : Env M 1)) rfl).trans
    exact source_core_sat_l φ _
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := (f.domain t).mp ht
    exact ⟨x, hx, (decode x hx).mp hp⟩
  · rintro ⟨x, hx, hxφ⟩
    exact (decode x hx).mpr hxφ

theorem truthSet_exists (f : Ft_rep_m I₀ G) {φ : Formula 1 1} (hc : φ.FreeClosed) :
    ∃ B, TruthSet f φ B := by
  let r : Fin 1 → Ft_rep_m I₀ G := fun _ => f
  let ψ := source_core_l φ
  have hψ := source_core_closed_l φ hc
  obtain ⟨B, hB⟩ := ZF.separation_exists_d ZF₀ (ft_point_schema_m ψ hψ)
    (ft_parameter_env_l KP₀ r f.condition) f.condition
  refine ⟨B, fun t => (hB t).trans ?_⟩
  have eqn (ht : M.mem t f.condition) :=
    (ft_point_schema_sat_l KP₀ ψ hψ r f.condition t).trans
      (point_trace zfc f hc ht (z := t)
        (fun x => ⟨fun hx => ⟨hx, (f.union x).mpr ⟨t, ht, hx⟩⟩, And.left⟩))
  exact ⟨fun h => ⟨h.1, (eqn h.1).mp h.2⟩, fun h => ⟨h.1, (eqn h.1).mpr h.2⟩⟩

variable (tower : Tower (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) k ω δ V P R) (g : Generic_d M P R P G)
local notation "N₀" => ft_structure_l ZF₀ tower.graph g
local notation "Q₀" => ft_class_l ZF₀ tower.graph g

/-- §2.1, equation (2) at the *raw tower quotient*: first form the
exact truth set on dom f. Then transfer generic membership back from
a potentially larger support. This also proves that the support of
the truth set is unchanged, not merely that a refinement exists. -/
theorem los_truthSet (f : Ft_rep_m I₀ G) {φ : Formula 1 1}
    (hc : φ.FreeClosed) {B : M.Domain} (hb : TruthSet f φ B) :
    At N₀ φ (Q₀ f) ↔ G B ∧ M.IsUnionOf f.support B := by
  have sub : M.MemberSubset B f.condition := fun t ht => ((hb t).mp ht).1
  let ρ : Env N₀ 1 := ⟨fun _ => Q₀ f, fun _ => Q₀ f⟩
  apply (source_core_sat_l φ ρ).symm.trans
  apply (ft_los_l zfc tower.omega tower.rank tower.carrier.refines tower.graph g
    (source_core_l φ) (source_core_closed_l φ hc) (fun _ => f) ρ (fun _ => rfl) f.condition).trans
  apply Iff.trans ?_ (tower.trace_generic_iff ZF₀ g f.generic f.union sub).symm
  constructor
  · rintro ⟨q, hq, below, ok⟩
    refine ⟨q, hq, below 0, fun z hz => ?_⟩
    obtain ⟨Y, uy⟩ := KP.exists_union KP₀ q
    obtain ⟨t, ht, cap⟩ := (ft_le_read_l ZF₀.1 uy f.union (below 0)).2 z hz
    exact ⟨t, (hb t).mpr ⟨ht, (point_trace zfc f hc ht cap).mp (ok z hz)⟩, cap⟩
  · rintro ⟨q, hq, below, ok⟩
    refine ⟨q, hq, fun _ => below, fun z hz => ?_⟩
    obtain ⟨t, ht, cap⟩ := ok z hz
    exact (point_trace zfc f hc (sub t ht) cap).mpr ((hb t).mp ht).2

/-- The “without loss of generality, dom(f) is the displayed set”
step after (2). The new representative is a literal restriction,
defines the same quotient element, and satisfies φ everywhere. -/
theorem restrict_truthSet (f : Ft_rep_m I₀ G) {φ : Formula 1 1}
    (hc : φ.FreeClosed) (h : At N₀ φ (Q₀ f)) :
    ∃ r : Ft_rep_m I₀ G,
      TruthSet f φ r.condition ∧ r.support = f.support ∧
      M.IsRestrictionOf I₀ r.graph f.graph r.condition ∧ Q₀ r = Q₀ f ∧
      ∀ t x, M.PairMember I₀ t x r.graph → At M φ x := by
  obtain ⟨B, hb⟩ := truthSet_exists zfc f hc
  obtain ⟨gb, ub⟩ := (los_truthSet zfc tower g f hc hb).mp h
  obtain ⟨F, hf⟩ := ZF.exists_restriction ZF₀ I₀ f.graph B
  have fn : M.IsSetFunction I₀ F :=
    ⟨hf.1, fun t x y tx ty => f.function.2 t x y ((hf.2 t x).mp tx).2 ((hf.2 t y).mp ty).2⟩
  have dom : M.IsDomainOf I₀ B F := by
    intro t
    constructor
    · intro ht
      obtain ⟨x, hx, _⟩ := ((hb t).mp ht).2
      exact ⟨x, (hf.2 t x).mpr ⟨ht, hx⟩⟩
    · rintro ⟨x, hx⟩
      exact ((hf.2 t x).mp hx).1
  let r : Ft_rep_m I₀ G := ⟨B, f.support, ub, F, fn, dom, gb⟩
  refine ⟨r, hb, rfl, hf, ?_, ?_⟩
  · have sub : M.MemberSubset B f.condition := fun t ht => ((hb t).mp ht).1
    have below : Ft_le_d (M := M) B f.condition := by
      refine ⟨f.support, f.support, ub, f.union, fun _ u => u, fun t ht => ⟨t, sub t ht, ?_⟩⟩
      exact fun x => ⟨fun hx => ⟨hx, (ub x).mpr ⟨t, ht, hx⟩⟩, And.left⟩
    refine (ft_class_eq_l ZF₀ tower.graph g r f).mpr
      ⟨B, gb, ft_le_refl_l ub, below, fun t ht => ?_⟩
    obtain ⟨x, hx⟩ := (dom t).mp ht
    exact ⟨x, x, (r.eval_at_l I₀ ZF₀.1 ht).mpr hx,
      (f.eval_at_l I₀ ZF₀.1 (sub t ht)).mpr ((hf.2 t x).mp hx).2, rfl⟩
  · intro t x hx
    obtain ⟨ht, tx⟩ := (hf.2 t x).mp hx
    obtain ⟨y, ty, py⟩ := ((hb t).mp ht).2
    exact f.function.2 t y x ty tx ▸ py

/-- Start with an arbitrary element of the raw ultrapower; no selected
global representative function or quotient well-foundedness is needed. -/
theorem representative_of_truth (a : (N₀).Domain) {φ : Formula 1 1}
    (hc : φ.FreeClosed) (h : At N₀ φ a) :
    ∃ f : Ft_rep_m I₀ G, Q₀ f = a ∧
      ∀ t x, M.PairMember I₀ t x f.graph → At M φ x := by
  induction a using Quotient.inductionOn with
  | h f =>
    obtain ⟨r, _, _, _, eqn, ok⟩ := restrict_truthSet zfc tower g f hc h
    exact ⟨r, eqn, ok⟩

end UltimateL.Prelim
