import UltimateL_WoodinDerivedODDefinition
import UltimateL_WoodinODPositiveTreeDescent
import UltimateL_WoodinHomStarEquality

/-! # Native OD scales in the actual Hom* derived model

The already verified topological Γ=Hom* comparison, which is independent
of the target closure, makes the canonical seed parameter-free definable
in the full collapse. Relativization of the native ordinal definition
and weak homogeneity then give the actual ground positive tree.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (L : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z L) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (j : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (j.map a))

include L gen ground in
/-- The actual canonical Hom* derived model's native OD definition
becomes an ambient OD definition. In particular, no separate
definability assumption is placed on the seed or on the poset. -/
theorem ambient_od_of_native_hom_star_od
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ S : E.Domain} (reals : Baire_d J (j.map w) R)
    (hom : ∀ A, E.mem A Γ ↔ HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=j) A)
    (seed : Seed (M:=E) Γ R S) (X : (relativeModel ZE S).Domain) (od : Od_d X) :
    Od_d (M:=E) X.val := by
  obtain ⟨Γ',top,_,uniq⟩ := exists_unique_hom_star_set C L gen j ground count pc sc hw wd reals
  have eq := uniq Γ hom
  exact ambient_od_of_native_od_of_top_gamma ZE reals (eq.symm ▸ top) seed X od

include L gen ground in
/-- The exact Steel §8.3 section has one ground positive tree, provided
a native OD norm graph with the stated domain/typing and the weak scale
limit law is supplied. It does not assume the graph OD in the ambient
model; that is a consequence of identifying the actual Hom* seed and
translating the native definition. It makes no complement claim. -/
theorem ground_positive_tree_of_native_hom_star_scale
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ S A κ : E.Domain} (reals : Baire_d J (j.map w) R)
    (hom : ∀ B, E.mem B Γ ↔ HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=j) B)
    (seed : Seed (M:=E) Γ R S) (H : (relativeModel ZE S).Domain) (od : Od_d H)
    (oκ : E.IsOrdinal κ) (aL : Relative.La_d S A) (φ : HcTwoFormula 1)
    (dom : ∀ x, (∃ h, Rd_entry_d x h H.val) ↔ CanonicalScaleSection S (j.map w) R A φ x)
    (typed : ∀ x h, Rd_entry_d x h H.val → Fn0_d (j.map w) (j.map w) x ∧ Fn0_d (j.map w) κ h)
    (lim : ∀ x h a V : E.Domain, Fn0_d (j.map w) (j.map w) x → Fn0_d (j.map w) κ h →
      Fn0_d (j.map w) V a →
      (∀ i y, Rd_entry_d i y a → CanonicalScaleSection S (j.map w) R A φ y) →
      (∀ n, E.mem n (j.map w) → ∀ y, Rd_entry_d n y a →
        ∃ g, Rd_entry_d y g H.val ∧ ∀ i, E.mem i n → ∀ p q,
          Rd_entry_d i p x → Rd_entry_d i q h → Rd_entry_d i p y ∧ Rd_entry_d i q g) →
      CanonicalScaleSection S (j.map w) R A φ x) :
    ∃ α Q F T : M.Domain, M.IsOrdinal α ∧ j.map α = κ ∧ M.IsCartesianProduct I Q w α ∧
      Fseq_space_d I w Q F ∧ Tree_d F T ∧
      ∀ x, Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map F) (j.map T) x ↔
        CanonicalScaleSection S (j.map w) R A φ x := by
  obtain ⟨reg,_,_⟩ := UltimateL.Prelim.inaccessible C sc
  have odH := ambient_od_of_native_hom_star_od C L gen j ground count pc sc hw wd reals hom seed H od
  exact ground_positive_tree_for_canonical_witness Z L gen j ground CE hw reg.isCardinal.1 oκ aL φ odH dom typed lim

#print axioms ambient_od_of_native_hom_star_od
#print axioms ground_positive_tree_of_native_hom_star_scale
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
