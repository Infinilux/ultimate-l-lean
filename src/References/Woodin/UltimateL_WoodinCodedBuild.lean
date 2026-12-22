import UltimateL_WoodinCodedHelpers
import UltimateL_WoodinDescentHelpers

/-!
Woodin 2019, §2.7(1): closure and composition lemmas connecting
`uniform_rank_definedOn` (`UltimateL_WoodinDescentHelpers`) to
`codedWitness_of_level_surjection`, `capture_from_coded_transitive_level`,
`cut_surjection_up`, `levelODAt_of_definable_ordinal`, and
`levelODAt_of_ja_ordinal` (`UltimateL_WoodinCodedHelpers`).
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

universe u

section UniformLevelClosure
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Pointwise specialization of `uniform_rank_definedOn`: an OD element `x ∈ A`
admits a reflecting rank `X = V_α` for `decode` with `A ∈ X`, an ordinal code
`q ∈ α` evaluating to `x`, and `DefinedOn X x`. -/
theorem definedOn_of_uniform_rank_mem {A x : M.Domain}
    (hx : M.mem x A) (od : Od_d (M := M) x) :
    ∃ α X q, V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧
      Lr_reflect_d decode X ∧ M.mem q α ∧ Od_eval_d I q x ∧
      DefinedOn (M := M) X x := by
  obtain ⟨α, X, v, lim, ax, reflect, hcod⟩ := uniform_rank_definedOn Z A
  obtain ⟨q, hq, ev, defn⟩ := (hcod x hx).mp od
  exact ⟨α, X, q, v, lim, ax, reflect, hq, ev, defn⟩

/-- Extract `DefinedOn` on a `Ja_d` level `Y` whenever `Y` is itself a
reflecting rank `V_α` for `decode` containing `x` and an ordinal OD code
`q ∈ α` evaluating to `x`. -/
theorem definedOn_of_ja_reflecting_rank {T β Y α q x : M.Domain}
    (_lev : Ja_d (M := M) T β Y) (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hx : M.mem x Y) (hq : M.mem q α) (ev : Od_eval_d I q x) :
    DefinedOn (M := M) Y x :=
  definedOn_of_uniform_witness Z v reflect hx hq ev

/-- Transport `DefinedOn` along an equality of levels. -/
theorem DefinedOn.cast_level {Y Y' x : M.Domain}
    (h : DefinedOn (M := M) Y x) (eq : Y = Y') : DefinedOn (M := M) Y' x :=
  eq ▸ h

include Z in
/-- Transport `DefinedOn` along `ja_value_unique_l`: two `Ja_d` witnesses over
the same seed and ordinal yield identical `DefinedOn` statements. -/
theorem definedOn_of_ja_eq {T β Y Y' x : M.Domain}
    (lev : Ja_d (M := M) T β Y) (lev' : Ja_d (M := M) T β Y')
    (defn : DefinedOn (M := M) Y x) : DefinedOn (M := M) Y' x :=
  defn.cast_level (ja_value_unique_l T (ZF.models_kpi_l Z) lev.2 lev'.2)

end UniformLevelClosure

section CutLevelClosure
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- Transport `LevelODAt` across equal `Ja_d` levels using `ja_value_unique_l`. -/
theorem levelODAt_of_ja_eq {B R T β Y Y' : M.Domain}
    (lev : Ja_d (M := M) T β Y) (lev' : Ja_d (M := M) T β Y')
    (od : LevelODAt Z d k B R T Y) : LevelODAt Z d k B R T Y' := by
  have eq : Y = Y' := ja_value_unique_l T (ZF.models_kpi_l Z) lev.2 lev'.2
  exact eq ▸ od

/-- Direct composition of `definedOn_of_uniform_witness`,
`levelODAt_of_definable_ordinal`, and `capture_from_coded_transitive_level`
yielding `RealCapture` in `K`. -/
theorem capture_of_uniform_rank_level {w r g x : K.Domain} {B T β Y f α q : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g) (hx : K.mem x r)
    (sub : M.MemberSubset B r.val)
    (ub : ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := M) w.val r.val B X τ l F)
    (s : Seed (M := M) B r.val T)
    (fn : M.IsSetFunctionFromTo I f r.val Y)
    (onto : M.IsSetSurjectiveOnto I f r.val Y)
    (subβ : M.MemberSubset β Y) (neβ : ∃ e, M.mem e β)
    (lev : Ja_d (M := M) T β Y)
    (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hxY : M.mem x.val Y) (hq : M.mem q α) (ev : Od_eval_d I q x.val)
    (hdef : ∀ b r' t : K.Domain, b.val = B → r'.val = r.val → t.val = T →
      Seed (M := K) b r' t → ∀ y : (relativeModel k t).Domain, y.val.val = Y →
        ∃ (χ : UnarySchema 1) (p : (relativeModel k t).Domain),
          (relativeModel k t).IsOrdinal p ∧
          ∀ z : (relativeModel k t).Domain,
            χ.denote ⟨fun _ => p, fun _ => p⟩ z ↔ z = y) :
    RealCapture k r g x :=
  capture_from_coded_transitive_level Z d k real good hx
    (levelODAt_of_definable_ordinal Z d k hdef)
    sub ub s fn onto subβ neβ lev
    (definedOn_of_uniform_witness Z v reflect hxY hq ev)

/-- Same as `capture_of_uniform_rank_level`, using a `K`-internal surjection
`g' : r → b` lifted to `M` via `cut_surjection_up`. -/
theorem capture_of_cut_ordinal_surjection {w r g x b f : K.Domain} {B T Y : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g) (hx : K.mem x r)
    (levelOD : LevelODAt Z d k B r.val T Y)
    (sub : M.MemberSubset B r.val)
    (ub : ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := M) w.val r.val B X τ l F)
    (s : Seed (M := M) B r.val T)
    (fn : K.IsSetFunctionFromTo J f r b)
    (onto : K.IsSetSurjectiveOnto J f r b)
    (lev : Ja_d (M := M) T b.val Y)
    (law : DefinedOn (M := M) Y x.val) :
    RealCapture k r g x := by
  obtain ⟨fnM, ontoM⟩ := cut_surjection_up Z d k fn onto
  exact capture_from_coded_level Z d k real good hx levelOD sub ub s fnM ontoM lev law

end CutLevelClosure

section BridgeBuild
variable {H : Structure.{0}} (Z : H.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- Connect `uniform_rank_definedOn` (via `definedOn_of_uniform_witness`) to
`codedWitness_of_level_surjection`. -/
theorem codedWitness_of_uniform_rank_surjection {w r x : K.Domain}
    {B T β Y f α q : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y)
    (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (subβ : H.MemberSubset β Y) (neβ : ∃ e, H.mem e β)
    (lev : Ja_d (M := H) T β Y)
    (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hxY : H.mem x.val Y) (hq : H.mem q α) (ev : Od_eval_d I q x.val)
    (od : LevelODAt Z d k B r.val T Y) :
    CodedWitness Z d k w r x :=
  codedWitness_of_level_surjection Z d k sub ub seed fn onto subβ neβ lev
    (definedOn_of_uniform_witness Z v reflect hxY hq ev) od

/-- Connect `uniform_rank_definedOn` + `levelODAt_of_definable_ordinal` +
`codedWitness_of_level_surjection` into a single `CodedWitness` constructor. -/
theorem codedWitness_of_uniform_rank_and_unary {w r x : K.Domain}
    {B T β Y f α q : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y)
    (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (subβ : H.MemberSubset β Y) (neβ : ∃ e, H.mem e β)
    (lev : Ja_d (M := H) T β Y)
    (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hxY : H.mem x.val Y) (hq : H.mem q α) (ev : Od_eval_d I q x.val)
    (hdef : ∀ b r' t : K.Domain, b.val = B → r'.val = r.val → t.val = T →
      Seed (M := K) b r' t → ∀ y : (relativeModel k t).Domain, y.val.val = Y →
        ∃ (χ : UnarySchema 1) (p : (relativeModel k t).Domain),
          (relativeModel k t).IsOrdinal p ∧
          ∀ z : (relativeModel k t).Domain,
            χ.denote ⟨fun _ => p, fun _ => p⟩ z ↔ z = y) :
    CodedWitness Z d k w r x :=
  codedWitness_of_uniform_rank_surjection Z d k sub ub seed fn onto subβ neβ lev
    v reflect hxY hq ev (levelODAt_of_definable_ordinal Z d k hdef)

/-- Connect `uniform_rank_definedOn` + `levelODAt_of_ja_ordinal` +
`codedWitness_of_level_surjection` into a single `CodedWitness` constructor. -/
theorem codedWitness_of_uniform_rank_and_ja {w r x : K.Domain}
    {B T β Y f α q : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y)
    (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (subβ : H.MemberSubset β Y) (neβ : ∃ e, H.mem e β)
    (lev : Ja_d (M := H) T β Y)
    (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hxY : H.mem x.val Y) (hq : H.mem q α) (ev : Od_eval_d I q x.val)
    (hja : ∀ b r' t : K.Domain, b.val = B → r'.val = r.val → t.val = T →
      ∀ sd : Seed (M := K) b r' t, ∀ y : (relativeModel k t).Domain, y.val.val = Y →
        ∃ (t₀ β' : (relativeModel k t).Domain) (jaSchema : UnarySchema 2),
          Od_d (M := relativeModel k t) t₀ ∧
          Ja_d (M := relativeModel k t) t₀ β' y ∧
          ∀ (p q' z : (relativeModel k t).Domain),
            jaSchema.denote ⟨fun i => [q', p].get i, fun _ => q'⟩ z ↔
              ∃ s, Od_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l t k sd.transitive))) p s ∧
                Ja_d (M := relativeModel k t) s q' z) :
    CodedWitness Z d k w r x :=
  codedWitness_of_uniform_rank_surjection Z d k sub ub seed fn onto subβ neβ lev
    v reflect hxY hq ev (levelODAt_of_ja_ordinal Z d k hja)

/-- Build a `CodedWitness` when the coding surjection `f : r → b` already lives
inside the cut `K`, lifting it to `H` via `cut_surjection_up`. -/
theorem codedWitness_of_cut_surjection {w r x b f : K.Domain} {B T Y : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : K.IsSetFunctionFromTo J f r b)
    (onto : K.IsSetSurjectiveOnto J f r b)
    (lev : Ja_d (M := H) T b.val Y)
    (law : DefinedOn (M := H) Y x.val)
    (od : LevelODAt Z d k B r.val T Y) :
    CodedWitness Z d k w r x := by
  obtain ⟨fnH, ontoH⟩ := cut_surjection_up Z d k fn onto
  exact ⟨B, T, b.val, Y, f.val, sub, ub, seed, fnH, ontoH, lev, law, od⟩

/-- Direct variant combining `uniform_rank_definedOn` (via `BoundedCode`) with
`codedWitness_of_level_surjection` for any `x` with an OD code inside a
`Ja_d` level `Y = V_α`. -/
theorem codedWitness_of_uniform_boundedCode {w r x : K.Domain}
    {B T β Y f α q : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y)
    (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (subβ : H.MemberSubset β Y) (neβ : ∃ e, H.mem e β)
    (lev : Ja_d (M := H) T β Y)
    (v : V_d I α Y) (reflect : Lr_reflect_d decode Y)
    (hxY : H.mem x.val Y) (hq : H.mem q α) (ev : Od_eval_d I q x.val)
    (od : LevelODAt Z d k B r.val T Y) :
    BoundedCode Z x.val ∧ CodedWitness Z d k w r x :=
  ⟨boundedCode_of_uniform_witness Z v reflect hxY hq ev,
    codedWitness_of_uniform_rank_surjection Z d k sub ub seed fn onto subβ neβ lev
      v reflect hxY hq ev od⟩

/-- Extract `WoodinPointwise` directly from a builder supplying the exact
remaining Track 10 data (a coded level `Y = J_β(T)` with local UB tests,
`DefinedOn Y x.val`, and a `UnarySchema 1` + ordinal parameter inside
`L^K(B, r)` pinning down `Y`). -/
def UniformCodedBuilder : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l C) →
    ∀ w R A S, Baire_d (pairs C) w R → V.MemberSubset A R →
      UniversalBaire (M := V) w R A → ∀ t : Seed (M := V) A R S,
      let Z := ZFC.models_zf_l C
      let M := relativeHOD Z t.transitive
      let H := ZFC.models_zf_l (relativeHOD_zfc Z t.transitive)
      ∀ d : RankCut H, ∀ k : (d.model H).Models ZFC, Ultimate (ZFC.models_zf_l k) →
        ∀ v r, Baire_d (pairs k) v r → ∀ x, (d.model H).mem x r →
          ¬ L_d (M := d.model H) x → V.mem x.val.val.val R →
          Od_d (M := relativeModel Z S) x.val.val →
          ∃ B T β Y f,
            M.MemberSubset B r.val ∧
            (∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
              Continuous (M := M) v.val r.val X τ l →
              ∃ F, BaireCertificate (M := M) v.val r.val B X τ l F) ∧
            Seed (M := M) B r.val T ∧
            M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP H)) f r.val Y ∧
            M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP H)) f r.val Y ∧
            M.MemberSubset β Y ∧ (∃ e, M.mem e β) ∧
            Ja_d (M := M) T β Y ∧
            DefinedOn (M := M) Y x.val ∧
            ∀ b r' t' : (d.model H).Domain, b.val = B → r'.val = r.val → t'.val = T →
              Seed (M := d.model H) b r' t' →
              ∀ y : (relativeModel (ZFC.models_zf_l k) t').Domain, y.val.val = Y →
                ∃ (χ : UnarySchema 1) (p : (relativeModel (ZFC.models_zf_l k) t').Domain),
                  (relativeModel (ZFC.models_zf_l k) t').IsOrdinal p ∧
                  ∀ z : (relativeModel (ZFC.models_zf_l k) t').Domain,
                    χ.denote ⟨fun _ => p, fun _ => p⟩ z ↔ z = y

theorem codedDescent_of_uniformCodedBuilder (build : UniformCodedBuilder) : CodedDescent := by
  intro V C cnt u w R A S hr sub ub t _ _ d k uk v r real x hx con out od
  obtain ⟨B, T, β, Y, f, hsub, hub, hseed, hfn, honto, hsubβ, hneβ, hlev, hdef, hOD⟩ :=
    build V C cnt u w R A S hr sub ub t d k uk v r real x hx con out od
  exact codedWitness_of_level_surjection _ d (ZFC.models_zf_l k)
    hsub hub hseed hfn honto hsubβ hneβ hlev hdef
    (levelODAt_of_definable_ordinal _ d (ZFC.models_zf_l k) hOD)

theorem woodin_of_uniformCodedBuilder (build : UniformCodedBuilder) : WoodinPointwise :=
  woodin_of_coded_descent (codedDescent_of_uniformCodedBuilder build)

theorem pointwise_of_uniformCodedBuilder (build : UniformCodedBuilder) :
    Derives ultimateZFC pointwiseSentence :=
  pointwise_of_coded_descent (codedDescent_of_uniformCodedBuilder build)

end BridgeBuild

#print axioms definedOn_of_uniform_rank_mem
#print axioms definedOn_of_ja_reflecting_rank
#print axioms definedOn_of_ja_eq
#print axioms levelODAt_of_ja_eq
#print axioms capture_of_uniform_rank_level
#print axioms capture_of_cut_ordinal_surjection
#print axioms codedWitness_of_uniform_rank_surjection
#print axioms codedWitness_of_uniform_rank_and_unary
#print axioms codedWitness_of_uniform_rank_and_ja
#print axioms codedWitness_of_cut_surjection
#print axioms codedWitness_of_uniform_boundedCode
#print axioms codedDescent_of_uniformCodedBuilder
#print axioms woodin_of_uniformCodedBuilder
#print axioms pointwise_of_uniformCodedBuilder
end UltimateL.Intro.RankMarker
