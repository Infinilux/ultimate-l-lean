import UltimateL_SteelExtRep
import UltimateL_SteelExtensionHelpers
import UltimateL_SteelAssembly

/-!
# Track 6 (Round 2): `Normalized` packaging, monotonicity, and `ExtensionRepresentation` reduction

Builds on `UltimateL_SteelExtRep` (`tagged_layer_support_exists`,
`labels_exists_in_tower`, `completeOn_pushforward`, `normalized_of_leveled_system`),
`UltimateL_SteelExtensionHelpers`, and `UltimateL_SteelAssembly` to provide:
1. `completeOn_restrict_pushforward`: pushforward + subset restriction of `CompleteOn`.
2. `normalized_of_stronger_bound`: downward monotonicity of `Normalized` in `T`.
3. `normalized_of_ground_base`: eliminates the separate obligations to construct
   `(X, p) ∈ M` and `Q ∈ N` by invoking `tagged_layer_support_exists` and
   `labels_exists_in_tower`.
4. `extensionRepresentation_of_tagged_measures`: exact reduction of
   `ExtensionRepresentation` to supplying only a ground base set `Z₀` and an
   extension-side measure sequence `(S, G)` on the canonical `(X, p, Q)`.
5. `wfSteel_of_groundTreeBaire_and_tagged_measures`: end-to-end composition
   into `WFSteel.{u}` via `wfSteel_of_groundTreeBaire_and_extension`.
6. `normalized_exists_badBranch_of_not_mem`: polarity wrapper from
   `UltimateL_SteelExtensionHelpers`.

All theorems are proved without `sorry` and without new axioms.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}}

/-! ## 1. Pushforward and downward monotonicity of `CompleteOn` / `Normalized` -/

/-- Pushing forward a `T`-complete filter along `f : Y → X` preserves
`CompleteOn S` for every subset `S ⊆ T`. -/
theorem completeOn_restrict_pushforward (Z : M.Models ZF) {S T Y X μ ν f : M.Domain}
    (filterμ : FilterZF.IsFilter_d (ℳ := M) Y μ)
    (ultraν : FilterZF.Maximal_d (ℳ := M) X ν)
    (closed : CompleteOn (M := M) T μ)
    (sub : M.MemberSubset S T)
    (fn : Fn0_d (M := M) Y X f)
    (push : ∀ A, M.mem A ν ↔
      M.MemberSubset A X ∧ ∃ B, M.mem B μ ∧
        ∀ y, M.mem y B ↔ M.mem y Y ∧ ∃ x, M.mem x A ∧ Rd_entry_d (M := M) y x f) :
    CompleteOn (M := M) S ν :=
  (completeOn_pushforward Z filterμ closed fn push).restrict Z sub ultraν.1.2.1

/-- `Normalized` is downward monotone in the completeness index set `T`:
any ground subset `T ⊆ W` inherits a `Normalized` representation from `W`. -/
theorem normalized_of_stronger_bound (CM : M.Models ZFC)
    {w P U R T W : M.Domain} {J : M.Domain → Prop}
    {V : M.Domain}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w V P)
    (a : CountablePresentation CM order g)
    {A : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain}
    (sub : M.MemberSubset T W)
    (norm : Normalized CM order g a w R W A) :
    Normalized CM order g a w R T A := by
  let Z := ZFC.models_zf_l CM
  let O := ct_order_l Z carrier order
  let ZD := preserves_zf_l O Z g
  obtain ⟨X, p, Q, S, G, fp, labels, fg, good, proj, test⟩ := norm
  refine ⟨X, p, Q, S, G, fp, labels, fg, fun n ν h => ?_, proj, test⟩
  obtain ⟨ultra, c⟩ := good n ν h
  exact ⟨ultra, c.restrict ZD (mapped_sub a.e sub) ultra.1.2.1⟩

/-- Combining `Normalized` at a single bound `T ∪ 𝒫(P) ∪ P ∪ ⋃P` gives `Source`
at `T` (re-exposing `enough` in pointwise form for downstream `ExtRep` builders). -/
theorem source_of_normalized_all (CM : M.Models ZFC)
    {w V P U R : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w V P)
    (a : CountablePresentation CM order g)
    {A : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain}
    (all : ∀ T, Normalized CM order g a w R T A) (T : M.Domain) :
    Source CM order g a w R T A :=
  enough CM order g carrier a all T

/-! ## 2. Packaging `Normalized` from canonical tagged-layer `(X, p)` and tower `Q` -/

/-- Construct `Normalized` by automatically building the ground tagged-layer
support `(X, p)` from `tagged_layer_support_exists` and the tower-side bijection
`Q : j w ≃ (j w)^{<ω}` from `labels_exists_in_tower`. The caller only needs to
supply a ground base set `Z₀` and an extension-side measure family `(S, G)`. -/
theorem normalized_of_ground_base (CM : M.Models ZFC)
    {w δ V P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ V)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w V P)
    (a : CountablePresentation CM order g)
    (A : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain)
    (Z₀ : M.Domain)
    (measures :
      ∀ (X p : M.Domain) (Q : (ft_structure_l (ZFC.models_zf_l CM) order g).Domain),
        (∀ z, M.mem z X ↔ ∃ k s, M.mem k w ∧ Fn0_d (M := M) k Z₀ s ∧ KPair_d M z k s) →
        Fn0_d (M := M) X X p →
        (∀ k s m t z z', M.mem k w → M.mem m w →
          (∀ b, M.mem b k ↔ M.mem b m ∨ b = m) →
          Fn0_d (M := M) k Z₀ s → Fn0_d (M := M) m Z₀ t →
          (∀ b, M.mem b m → ∀ y, Rd_entry_d (M := M) b y t ↔ Rd_entry_d (M := M) b y s) →
          KPair_d M z k s → KPair_d M z' m t →
          Rd_entry_d (M := M) z z' p) →
        Labels (M := ft_structure_l (ZFC.models_zf_l CM) order g) (a.j w) Q →
        ∃ S G,
          Fn0_d (M := extension_l M (ZFC.models_zf_l CM) P U P J) (a.e.map w) S G ∧
          (∀ n ν, Rd_entry_d n ν G →
            FilterZF.Maximal_d (a.e.map X) ν ∧ CompleteOn (a.e.map T) ν) ∧
          (∀ x, (extension_l M (ZFC.models_zf_l CM) P U P J).mem x (a.i.map (a.j R)) →
            ∀ n m ν ρ, Rd_entry_d n ν G → Rd_entry_d m ρ G →
              Step (a.i.map Q) x n m → Projects ν ρ (a.e.map p)) ∧
          ∀ x, (extension_l M (ZFC.models_zf_l CM) P U P J).mem x (a.i.map (a.j R)) →
            ((extension_l M (ZFC.models_zf_l CM) P U P J).mem x A ↔
              ¬ BadBranch (a.e.map w) (a.e.map X) (a.i.map Q) (a.e.map p) G x)) :
    Normalized CM order g a w R T A := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨_, X, p, _, memX, fp, pref⟩ := tagged_layer_support_exists Z (Z₀ := Z₀) hw
  obtain ⟨Q, labels⟩ := labels_exists_in_tower CM order g hw rank carrier a
  obtain ⟨S, G, fg, good, proj, test⟩ := measures X p Q memX fp pref labels
  exact normalized_of_leveled_system CM (_δ := δ) (_V := V) order g a A X p Q S G fp labels fg good proj test

/-- The exact remaining obligation of `ExtensionRepresentation` after
discharging `(X, p) ∈ M` and `Q ∈ N`: supply a ground base set `Z₀` and an
extension-side coded measure system `(S, G)` on the canonical tagged support. -/
def TaggedExtensionMeasures : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ (s : Window c) (a : CountablePresentation c.C s.order s.generic)
      (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      let E := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
      ∀ A, E.MemberSubset A (a.i.map (a.j R)) →
        UniversalBaire (M := E) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        ∀ T, ∃ Z₀ : c.M.Domain,
          ∀ (X p : c.M.Domain)
            (Q : (ft_structure_l (ZFC.models_zf_l c.C) s.order s.generic).Domain),
            (∀ z, c.M.mem z X ↔ ∃ k t, c.M.mem k c.w ∧ Fn0_d (M := c.M) k Z₀ t ∧ KPair_d c.M z k t) →
            Fn0_d (M := c.M) X X p →
            (∀ k t m u z z', c.M.mem k c.w → c.M.mem m c.w →
              (∀ b, c.M.mem b k ↔ c.M.mem b m ∨ b = m) →
              Fn0_d (M := c.M) k Z₀ t → Fn0_d (M := c.M) m Z₀ u →
              (∀ b, c.M.mem b m → ∀ y, Rd_entry_d (M := c.M) b y u ↔ Rd_entry_d (M := c.M) b y t) →
              KPair_d c.M z k t → KPair_d c.M z' m u →
              Rd_entry_d (M := c.M) z z' p) →
            Labels (M := ft_structure_l (ZFC.models_zf_l c.C) s.order s.generic) (a.j c.w) Q →
            ∃ S G,
              Fn0_d (M := E) (a.e.map c.w) S G ∧
              (∀ n ν, Rd_entry_d n ν G →
                FilterZF.Maximal_d (a.e.map X) ν ∧ CompleteOn (a.e.map T) ν) ∧
              (∀ x, E.mem x (a.i.map (a.j R)) →
                ∀ n m ν ρ, Rd_entry_d n ν G → Rd_entry_d m ρ G →
                  Step (a.i.map Q) x n m → Projects ν ρ (a.e.map p)) ∧
              ∀ x, E.mem x (a.i.map (a.j R)) →
                (E.mem x A ↔ ¬ BadBranch (a.e.map c.w) (a.e.map X) (a.i.map Q) (a.e.map p) G x)

/-- `TaggedExtensionMeasures` implies `ExtensionRepresentation` unconditionally. -/
theorem extensionRepresentation_of_tagged_measures
    (h : TaggedExtensionMeasures.{u}) :
    ExtensionRepresentation.{u} := by
  intro c wf s a R real E A sub ub T
  obtain ⟨Z₀, measures⟩ := h c wf s a R real A sub ub T
  exact normalized_of_ground_base c.C s.order s.generic c.omega s.rank s.carrier a A Z₀ measures

/-- End-to-end reduction of `WFSteel` to `GroundTreeBaire` and
`TaggedExtensionMeasures`, composing `wfSteel_of_groundTreeBaire_and_extension`
with `extensionRepresentation_of_tagged_measures`. -/
theorem wfSteel_of_groundTreeBaire_and_tagged_measures
    (gtb : GroundTreeBaire.{u})
    (tm : TaggedExtensionMeasures.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundTreeBaire_and_extension gtb (extensionRepresentation_of_tagged_measures tm)

/-- Polarity extraction from `normalized_of_ground_base`: for any real outside
`A`, there is a `BadBranch` witness over the canonical `(X, p, Q)`. -/
theorem normalized_badBranch_of_not_mem_at (CM : M.Models ZFC)
    {w P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (a : CountablePresentation CM order g)
    {A x : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain}
    (norm : Normalized CM order g a w R T A)
    (hx : (extension_l M (ZFC.models_zf_l CM) P U P J).mem x (a.i.map (a.j R)))
    (notMem : ¬ (extension_l M (ZFC.models_zf_l CM) P U P J).mem x A) :
    ∃ X p Q S G, Fn0_d (M := M) X X p ∧
      Labels (M := ft_structure_l (ZFC.models_zf_l CM) order g) (a.j w) Q ∧
      Fn0_d (M := extension_l M (ZFC.models_zf_l CM) P U P J) (a.e.map w) S G ∧
      BadBranch (M := extension_l M (ZFC.models_zf_l CM) P U P J)
        (a.e.map w) (a.e.map X) (a.i.map Q) (a.e.map p) G x :=
  Normalized.exists_badBranch_of_not_mem CM order g a norm hx notMem

end UltimateL.Sealing.Measure
