import UltimateL_WoodinBridge
import UltimateL_TreeComplement

/-!
# Helper lemmas for Woodin §2.7(1) `CodedWitness`, `LocalTreeUB`, and `LevelODAt`

Provides `sorry`-free structural reductions toward `CodedDescent`:
1. `trim_surjection_to_subset` and `surjection_to_rank_height`: ambient surjection
   trimming and rank-height composition.
2. `cut_surjection_up`, `coded_level_down_of_transitive`,
   `capture_from_coded_transitive_level`, and `codedWitness_of_level_surjection`:
   descending transitive Jensen levels `Y = J_β(T)` coded by a surjection `f : r → Y`.
3. `LocalTreeUB`, `LocalTreeBaire`, `localTreeUB_of_localTreeBaire`:
   local complementing-tree characterization on forcings `(P, U) ∈ d.X`.
4. `levelODAt_of_definable_ordinal`, `levelODAt_of_unary_ordinal`, and
   `levelODAt_of_ja_ordinal`: sufficient ordinal-definability criteria for `LevelODAt`.
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal Stationary

universe u

section AmbientHelpers
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Restrict an ambient surjection `f : r → X` to any nonempty subset `S ⊆ X`
using a fixed default `e ∈ S`. -/
theorem trim_surjection_to_subset {r X S f : M.Domain}
    (fn : M.IsSetFunctionFromTo I f r X) (onto : M.IsSetSurjectiveOnto I f r X)
    (sub : M.MemberSubset S X) (ne : ∃ e, M.mem e S) :
    ∃ g, M.IsSetFunctionFromTo I g r S ∧ M.IsSetSurjectiveOnto I g r S := by
  obtain ⟨e, he⟩ := ne
  obtainₛ (point) g, fg, law := ⟪x ∈ r ↦ a ∈ S |
    (a ∈ S ∧ rd_entry0_sat_l(x,a,f)) ∨
    (a = e ∧ ¬(∃ b ∈ S, rd_entry0_sat_l(x,b,f)))⟫ using I
  case value =>
    intro x _
    by_cases h : ∃ b, M.mem b S ∧ Rd_entry_d x b f
    · obtain ⟨b, hb, xb⟩ := h
      exact ⟨b, hb, .inl ⟨hb, xb⟩, fun a t =>
        t.elim (fun ha => fn.1.2 x b a xb ha.2) (fun bad => (bad.2 ⟨b, hb, xb⟩).elim)⟩
    · exact ⟨e, he, .inr ⟨rfl, h⟩, fun a t =>
        t.elim (fun ha => (h ⟨a, ha⟩).elim) (fun h' => h'.1.symm)⟩
  refine ⟨g, fg, ?_⟩
  intro a ha
  obtain ⟨x, hx, xa⟩ := onto a (sub a ha)
  exact ⟨x, hx, (law x a).mpr ⟨hx, .inl ⟨ha, xa⟩⟩⟩

/-- Compose a surjection `f : r → Y` onto a transitive set `Y` with the
gap-free rank image `ZF.rk_image_l` to produce a surjection `r → α` onto
the rank height `α` of `Y`. -/
theorem surjection_to_rank_height {r Y f : M.Domain} (tY : M.TransitiveSet Y)
    (fn : M.IsSetFunctionFromTo I f r Y) (onto : M.IsSetSurjectiveOnto I f r Y) :
    ∃ α g, M.IsOrdinal α ∧ M.IsSetFunctionFromTo I g r α ∧
      M.IsSetSurjectiveOnto I g r α := by
  obtain ⟨α, F, oa, hF, sF, _⟩ := ZF.rk_image_l I Z tY
  obtainₛ (point) g, fg, law := ⟪x ∈ r ↦ a ∈ α |
    ∃ y ∈ Y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,a,F)⟫ using I
  case value =>
    intro x hx
    obtain ⟨y, hy, xy⟩ := fn.2.2 x hx
    obtain ⟨a, ha, ya⟩ := hF.2.2 y hy
    refine ⟨a, ha, ⟨y, hy, xy, ya⟩, ?_⟩
    rintro b ⟨z, _, xz, zb⟩
    obtain rfl := fn.1.2 x y z xy xz
    exact hF.1.2 y a b ya zb
  refine ⟨α, g, oa, fg, ?_⟩
  intro a ha
  obtain ⟨y, hy, ya⟩ := sF a ha
  obtain ⟨x, hx, xy⟩ := onto y hy
  exact ⟨x, hx, (law x a).mpr ⟨hx, y, hy, xy, ya⟩⟩

end AmbientHelpers

section CutHelpers
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)
local_alias "tr" => v_transitive_l I d.rank

/-- Local `TreeUB`: complementing trees only for forcings `(P, U)` inside `d.X`. -/
def LocalTreeUB (w A : M.Domain) : Prop :=
  ∀ P U, M.mem P d.X → M.mem U d.X → Cond_order_d M P U P →
    ∃ H Y F T S, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧ Tree_d (M := M) F T ∧ Tree_d (M := M) F S ∧
      (∀ x, Fn0_d (M := M) w w x →
        (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A)) ∧
      Cr_force_cover_d (M := M) P U w Y F T S

/-- Local `TreeBaire`: forced-complement version matching `UltimateL_TreeComplement.lean`. -/
def LocalTreeBaire (w R A : M.Domain) : Prop :=
  ∀ P U, M.mem P d.X → M.mem U d.X → Cond_order_d M P U P →
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      QComplements (M := M) P U w Y F T S

/-- Convert `LocalTreeBaire` to `LocalTreeUB` via `force_cover_of_complement`. -/
theorem localTreeUB_of_localTreeBaire {w R A : M.Domain}
    (h : LocalTreeBaire Z d w R A) : LocalTreeUB Z d w A := by
  intro P U hP hU ord
  obtain ⟨H, Y, F, T, S, oh, ⟨_, alpha, words, t, s, pair⟩, comp⟩ := h P U hP hU ord
  exact ⟨H, Y, F, T, S, oh, alpha, words, t, s, pair,
    force_cover_of_complement Z ord ((qComplements_iff P U w Y F T S).mp comp)⟩

/-- Lift a coding surjection `g : r → b` already inside `K` back up to `M`. -/
theorem cut_surjection_up {r b g : K.Domain}
    (fn : K.IsSetFunctionFromTo J g r b) (onto : K.IsSetSurjectiveOnto J g r b) :
    M.IsSetFunctionFromTo I g.val r.val b.val ∧
    M.IsSetSurjectiveOnto I g.val r.val b.val := by
  refine ⟨fn0_function_l (ZF.modelsKP Z) ((rt_fn_l tr d.ne Z.1 r b g).mp
    (fn0_of_function_l (ZF.modelsKP k) fn)), ?_⟩
  intro y hy
  let y' : K.Domain := ⟨y, tr _ b.property _ hy⟩
  obtain ⟨x, hx, xy⟩ := onto y' hy
  exact ⟨x.val, hx, (rt_entry_l tr d.ne Z.1 x y' g).mp xy⟩

/-- Descend a transitive Jensen level `Y = J_β(T)` coded by a surjection `f : r → Y`
in `M` directly into `K`. -/
theorem coded_level_down_of_transitive {r T x : K.Domain} {β Y f : M.Domain}
    (tY : M.TransitiveSet Y)
    (fn : M.IsSetFunctionFromTo I f r.val Y) (onto : M.IsSetSurjectiveOnto I f r.val Y)
    (subβ : M.MemberSubset β Y) (neβ : ∃ e, M.mem e β)
    (lev : Ja_d (M := M) T.val β Y) (defn : DefinedOn (M := M) Y x.val) :
    ∃ b y g : K.Domain, b.val = β ∧ y.val = Y ∧ g.val = f ∧
      Ja_d (M := K) T b y ∧ DefinedOn (M := K) y x ∧
      K.IsSetFunctionFromTo J g r y ∧ K.IsSetSurjectiveOnto J g r y := by
  obtain ⟨fβ, fnβ, ontoβ⟩ := trim_surjection_to_subset Z fn onto subβ neβ
  obtain ⟨θ, ht⟩ := theta_exists Z r.val
  have lt := surjection_below_theta Z ht lev.1 fnβ ontoβ
  have low := (v_ordinal_l I d.rank).transitive θ (theta_below_cut Z d k ht) β lt
  obtain ⟨b, y, eb, ey, hJ, ldef⟩ := level_down Z d k low lev defn
  obtain ⟨a, g, ea, eg, _, fg, og⟩ := coded_set_down Z d k tY fn onto
  have ya : a = y := Subtype.ext (ea.trans ey.symm)
  subst ya
  exact ⟨b, a, g, eb, ey, eg, hJ, ldef, fg, og⟩

/-- Capture wrapper accepting a surjection `f : r → Y` onto the transitive level `Y`
rather than directly onto the level ordinal `β`. -/
theorem capture_from_coded_transitive_level {w r g x : K.Domain} {B T β Y f : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g) (hx : K.mem x r)
    (levelOD : LevelODAt Z d k B r.val T Y)
    (sub : M.MemberSubset B r.val)
    (ub : ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := M) w.val r.val B X τ l F)
    (s : Seed (M := M) B r.val T)
    (fn : M.IsSetFunctionFromTo I f r.val Y)
    (onto : M.IsSetSurjectiveOnto I f r.val Y)
    (subβ : M.MemberSubset β Y) (neβ : ∃ e, M.mem e β)
    (lev : Ja_d (M := M) T β Y) (law : DefinedOn (M := M) Y x.val) :
    RealCapture k r g x := by
  obtain ⟨fβ, fnβ, ontoβ⟩ := trim_surjection_to_subset Z fn onto subβ neβ
  exact capture_from_coded_level Z d k real good hx levelOD sub ub s fnβ ontoβ lev law

/-- Derive `LevelODAt Z d k B R T Y` whenever inside every `relativeModel k t`
the level `y` with `y.val.val = Y` is uniquely defined by a `UnarySchema 1`
from an ordinal parameter `p`. -/
theorem levelODAt_of_definable_ordinal {B R T Y : M.Domain}
    (hdef : ∀ b r t : K.Domain, b.val = B → r.val = R → t.val = T →
      Seed (M := K) b r t → ∀ y : (relativeModel k t).Domain, y.val.val = Y →
        ∃ (χ : UnarySchema 1) (p : (relativeModel k t).Domain),
          (relativeModel k t).IsOrdinal p ∧
          ∀ z : (relativeModel k t).Domain,
            χ.denote ⟨fun _ => p, fun _ => p⟩ z ↔ z = y) :
    LevelODAt Z d k B R T Y := by
  intro b r t hb hr ht seed y hy
  obtain ⟨χ, p, op, uniq⟩ := hdef b r t hb hr ht seed y hy
  exact od_of_unique_l (la_model_zf_l t k seed.transitive) χ ⟨fun _ => p, fun _ => p⟩
    (fun _ => op) uniq

/-- Variant using `Ja_d` uniqueness (`ja_value_unique_l`) when the seed `t₀` is
itself `Od_d` in `relativeModel k t`. -/
theorem levelODAt_of_ja_ordinal {B R T Y : M.Domain}
    (hja : ∀ b r t : K.Domain, b.val = B → r.val = R → t.val = T →
      ∀ seed : Seed (M := K) b r t, ∀ y : (relativeModel k t).Domain, y.val.val = Y →
        ∃ (t₀ β : (relativeModel k t).Domain) (jaSchema : UnarySchema 2),
          Od_d (M := relativeModel k t) t₀ ∧
          Ja_d (M := relativeModel k t) t₀ β y ∧
          ∀ (p q z : (relativeModel k t).Domain),
            jaSchema.denote ⟨fun i => [q, p].get i, fun _ => q⟩ z ↔
              ∃ s, Od_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l t k seed.transitive))) p s ∧
                Ja_d (M := relativeModel k t) s q z) :
    LevelODAt Z d k B R T Y := by
  intro b r t hb hr ht seed y hy
  obtain ⟨t₀, β, jaSchema, od_t, ja, ja_read⟩ := hja b r t hb hr ht seed y hy
  let W := la_model_zf_l t k seed.transitive
  let IW := kp_pair_l (ZF.modelsKP W)
  obtain ⟨p, hp⟩ := (od_code_range_l IW W).mp od_t
  refine od_of_unique_l W jaSchema ⟨fun i => [β, p].get i, fun _ => β⟩
    (Fin.cases ja.1 (Fin.cases (od_eval_ordinal_l IW W hp) (fun i => i.elim0))) ?_
  intro z
  refine (ja_read p β z).trans ?_
  constructor
  · rintro ⟨s, hs, jz⟩
    obtain rfl := od_eval_unique_l IW W hs hp
    exact ja_value_unique_l s (ZF.models_kpi_l W) jz.2 ja.2
  · rintro rfl
    exact ⟨t₀, hp, ja⟩

end CutHelpers

section BridgeHelpers
variable {H : Structure.{0}} (Z : H.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)

/-- Construct `CodedWitness` directly from a coding surjection `f : r → Y` onto a
transitive Jensen level `Y = J_β(T)` in `H`. -/
theorem codedWitness_of_level_surjection {w r x : K.Domain} {B T β Y f : H.Domain}
    (sub : H.MemberSubset B r.val)
    (ub : ∀ X τ l, H.mem X d.X → Topology (M := H) X τ →
      Continuous (M := H) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := H) w.val r.val B X τ l F)
    (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y)
    (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (subβ : H.MemberSubset β Y) (neβ : ∃ e, H.mem e β)
    (lev : Ja_d (M := H) T β Y)
    (law : DefinedOn (M := H) Y x.val)
    (od : LevelODAt Z d k B r.val T Y) :
    CodedWitness Z d k w r x := by
  obtain ⟨fβ, fnβ, ontoβ⟩ := trim_surjection_to_subset Z fn onto subβ neβ
  exact ⟨B, T, β, Y, fβ, sub, ub, seed, fnβ, ontoβ, lev, law, od⟩

end BridgeHelpers
end UltimateL.Intro.RankMarker
