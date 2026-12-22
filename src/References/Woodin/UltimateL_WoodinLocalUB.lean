import UltimateL_WoodinLevelCapture
import UltimateL_TreeComplement
import UltimateL_ResidualBranch

/-!
# Local UB Test and `LevelODAt` Helper Lemmas (Woodin §2.7(1))

Connects `LocalUBAt` (the rank-cut-restricted universally Baire test
required by `capture_from_coded_level`) to local complementing trees
(`LocalTreeUB` / `LocalTreeBaire`), and provides `LevelODAt` reduction
and monotonicity lemmas in terms of `BoundedCode` and parameter-free
ordinal definitions (`UnarySchema 1`).
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal Stationary

universe u

section LevelOD
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)

/-- `LevelODAt` depends only on a single witness tuple in `K` and `relativeModel k t`,
because `b`, `r`, `t`, and `y` are uniquely determined by extensionality of `Subtype.val`. -/
theorem levelODAt_of_witness {B R T Y : M.Domain}
    {b r t : K.Domain} (hb : b.val = B) (hr : r.val = R) (ht : t.val = T)
    (seed : Seed (M := K) b r t)
    {y : (relativeModel k t).Domain} (hy : y.val.val = Y)
    (od : Od_d (M := relativeModel k t) y) :
    LevelODAt Z d k B R T Y := by
  intro b' r' t' hb' hr' ht' _ y' hy'
  obtain rfl : b' = b := Subtype.ext (hb'.trans hb.symm)
  obtain rfl : r' = r := Subtype.ext (hr'.trans hr.symm)
  obtain rfl : t' = t := Subtype.ext (ht'.trans ht.symm)
  obtain rfl : y' = y := Subtype.ext (Subtype.ext (hy'.trans hy.symm))
  exact od

/-- Characterization of `LevelODAt` via `BoundedCode` inside `relativeModel k t`. -/
theorem levelODAt_of_boundedCode {B R T Y : M.Domain}
    (h : ∀ b r t : K.Domain, b.val = B → r.val = R → t.val = T →
      ∀ seed : Seed (M := K) b r t, ∀ y : (relativeModel k t).Domain,
        y.val.val = Y → BoundedCode (la_model_zf_l t k seed.transitive) y) :
    LevelODAt Z d k B R T Y := by
  intro b r t hb hr ht seed y hy
  exact (od_iff_boundedCode (la_model_zf_l t k seed.transitive)).mpr
    (h b r t hb hr ht seed y hy)

/-- Converse: any `LevelODAt` witness yields a `BoundedCode` inside `relativeModel k t`. -/
theorem boundedCode_of_levelODAt {B R T Y : M.Domain}
    (od : LevelODAt Z d k B R T Y)
    {b r t : K.Domain} (hb : b.val = B) (hr : r.val = R) (ht : t.val = T)
    (seed : Seed (M := K) b r t)
    {y : (relativeModel k t).Domain} (hy : y.val.val = Y) :
    BoundedCode (la_model_zf_l t k seed.transitive) y :=
  (od_iff_boundedCode (la_model_zf_l t k seed.transitive)).mp
    (od b r t hb hr ht seed y hy)

/-- A single `BoundedCode` witness in `relativeModel k t` suffices for `LevelODAt`. -/
theorem levelODAt_of_single_boundedCode {B R T Y : M.Domain}
    {b r t : K.Domain} (hb : b.val = B) (hr : r.val = R) (ht : t.val = T)
    (seed : Seed (M := K) b r t)
    {y : (relativeModel k t).Domain} (hy : y.val.val = Y)
    (code : BoundedCode (la_model_zf_l t k seed.transitive) y) :
    LevelODAt Z d k B R T Y :=
  levelODAt_of_witness Z d k hb hr ht seed hy
    ((od_iff_boundedCode (la_model_zf_l t k seed.transitive)).mpr code)

/-- If `y` (with `y.val.val = Y`) is uniquely definable in `relativeModel k t`
by a parameter-free `UnarySchema 1` using a single ordinal parameter `β`,
then `LevelODAt Z d k B R T Y` holds immediately via `od_of_unique_l`. -/
theorem levelODAt_of_unary_ordinal {B R T Y : M.Domain}
    {b r t : K.Domain} (hb : b.val = B) (hr : r.val = R) (ht : t.val = T)
    (seed : Seed (M := K) b r t)
    {y β : (relativeModel k t).Domain} (hy : y.val.val = Y)
    (oβ : (relativeModel k t).IsOrdinal β)
    (ψ : UnarySchema 1)
    (uniq : ∀ z, ψ.denote (⟨fun _ => β, fun _ => β⟩ : Env (relativeModel k t) 1) z ↔ z = y) :
    LevelODAt Z d k B R T Y := by
  let W := la_model_zf_l t k seed.transitive
  have od : Od_d (M := relativeModel k t) y :=
    od_of_unique_l W ψ ⟨fun _ => β, fun _ => β⟩ (fun _ => oβ) uniq
  exact levelODAt_of_witness Z d k hb hr ht seed hy od

end LevelOD

section LocalUB
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank

/-- Local universally Baire test restricted to topological spaces in `d.X`. -/
def LocalUBAt (w R B : M.Domain) : Prop :=
  ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
    Continuous (M := M) w R X τ l →
    ∃ F, BaireCertificate (M := M) w R B X τ l F

/-- Global `UniversalBaire` trivially implies `LocalUBAt`. -/
theorem localUBAt_of_ub {w R B : M.Domain} (ub : UniversalBaire (M := M) w R B) :
    LocalUBAt Z d w R B :=
  fun X τ l _ ht hc => ub X τ l ht hc

/-- Monotonicity of `LocalUBAt` under shrinking the rank cut. -/
theorem localUBAt_mono {d' : RankCut Z} (sub : M.MemberSubset d.X d'.X)
    {w R B : M.Domain} (ub : LocalUBAt Z d' w R B) :
    LocalUBAt Z d w R B :=
  fun X τ l hx ht hc => ub X τ l (sub X hx) ht hc

/-- Packaging `LocalUBAt` directly into `capture_from_coded_level`. -/
theorem capture_from_localUB (k : K.Models ZF) {w r g x : K.Domain} {B T β Y f : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP k)) w r) (good : TopGamma (M := K) w r g)
    (hx : K.mem x r) (levelOD : LevelODAt Z d k B r.val T Y)
    (sub : M.MemberSubset B r.val) (ub : LocalUBAt Z d w.val r.val B)
    (s : Seed (M := M) B r.val T)
    (fn : M.IsSetFunctionFromTo I f r.val β)
    (onto : M.IsSetSurjectiveOnto I f r.val β)
    (lev : Ja_d (M := M) T β Y) (law : DefinedOn (M := M) Y x.val) :
    RealCapture k r g x :=
  capture_from_coded_level Z d k real good hx levelOD sub ub s fn onto lev law

/-- Local `TreeUB`: complementing trees only for forcings `(P, U)` inside `d.X`. -/
def LocalTreeUB (w A : M.Domain) : Prop :=
  ∀ P U, M.mem P d.X → M.mem U d.X → Cond_order_d M P U P →
    ∃ H Y F T S, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧ Tree_d F T ∧ Tree_d F S ∧
      (∀ x, Fn0_d (M := M) w w x →
        (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A)) ∧
      Cr_force_cover_d (M := M) P U w Y F T S

/-- Local `TreeBaire`: literal forced-complement version matching `UltimateL_TreeComplement.lean`. -/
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

/-- Helper: `open_poset` for a topology on `X ∈ d.X` yields `(P, U)` inside `d.X`. -/
theorem open_poset_in_cut (k : K.Models ZF) {X τ : M.Domain}
    (hX : M.mem X d.X) (top : Topology (M := M) X τ) :
    ∃ P U, M.mem P d.X ∧ M.mem U d.X ∧ OpenPoset (M := M) X τ P U := by
  let J := kp_pair_l (ZF.modelsKP k)
  let xK : K.Domain := ⟨X, hX⟩
  obtain ⟨pX, hpX⟩ := ZF.exists_powerSet k xK
  have full := rank_inclusion tr d.ne
  have hT : M.mem τ d.X :=
    v_subset_mem_l I d.rank pX.property (fun U hU => by
      let uK : K.Domain := ⟨U, v_subset_mem_l I d.rank hX (top.1.2.1 U hU)⟩
      exact (hpX uK).mpr (fun a ha => top.1.2.1 U hU a.val ha))
  obtainₛ P, hP := ⟪p ∈ τ | ∃ x, x ∈ p⟫
  obtainₛ U, rel, hU := ⟪p, q ∈ P | p ⊆ q⟫ using (I)
  have hPmem : M.mem P d.X :=
    v_subset_mem_l I d.rank hT (fun p hp => ((hP p).mp hp).1)
  let pK : K.Domain := ⟨P, hPmem⟩
  obtain ⟨prod, hprod⟩ := ZF.exists_cartesianProduct k J pK pK
  have prodM := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z))
    (fun z : K.Domain => z.val) (fun _ _ e => Subtype.ext e) full hprod
  have hUmem : M.mem U d.X :=
    v_subset_mem_l I d.rank prod.property (fun pair hp => by
      obtain ⟨a, b, hcodes⟩ := rel.1 pair hp
      have ⟨ha, hb⟩ := rel.2 a b ⟨pair, hcodes, hp⟩
      exact (prodM pair).mpr ⟨a, ha, b, hb, hcodes⟩)
  exact ⟨P, U, hPmem, hUmem, top, hP, hU⟩

/-- Derive `LocalUBAt` from `LocalTreeUB` by restricting `tree_top_countable`
to spaces `X' ∈ d.X`. -/
theorem localUBAt_of_local_trees (C : M.Models ZFC) (k : K.Models ZF)
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    {w R B : M.Domain} (reals : Baire_d I w R)
    (ltree : LocalTreeUB Z d w B) : LocalUBAt Z d w R B := by
  intro X' T' f' hX' top cont
  by_cases ne : ∃ a, M.mem a X'
  · obtain ⟨P', U', hP', hU', ord⟩ := open_poset_in_cut Z d k hX' top
    obtain ⟨H', Y', F', T₁, T₂, _, alphabet, words, _, _, pair, cover⟩ :=
      ltree P' U' hP' hU' (ord.cond Z)
    obtain ⟨μ', _, branch⟩ := branch_name Z ord C ne cont reals cover
    exact residual_certificate Z ord count words branch reals cont alphabet pair
  · exact empty_baire Z w R B f' top ne

/-- Direct corollary from `LocalTreeBaire` (`QComplements` on forcings in `d.X`). -/
theorem localUBAt_of_local_complement (C : M.Models ZFC) (k : K.Models ZF)
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    {w R B : M.Domain} (reals : Baire_d I w R)
    (h : LocalTreeBaire Z d w R B) : LocalUBAt Z d w R B :=
  localUBAt_of_local_trees Z d C k count reals (localTreeUB_of_localTreeBaire Z d h)

end LocalUB

end UltimateL.Intro.RankMarker
