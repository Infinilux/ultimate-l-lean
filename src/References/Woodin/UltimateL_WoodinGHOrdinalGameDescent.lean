import UltimateL_WoodinGHDecoderWidth
import UltimateL_WoodinGHCountableTreePositive
import YesMetaZFC.SetTheory.Card.OrdinalCardinality

/-! The ordinal-game descent in Larson 7.6, for one receiving full-real seed
and one ordinal below its own Theta. Every external play and every strategy
graph is pulled back, so the winning side for every old payoff is preserved.
No determinacy for ordinal games in the outer universe is assumed or asserted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {R A S : M.Domain} (t : Seed (M:=M) A R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z t.transitive
local_alias "I" => kp_pair_l (ZF.modelsKP W)
private def inSeed : FullMap L M :=
  ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
local_alias "incl" => inSeed Z t

private theorem carrierBudget {w κ θ : L.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ)
    (lo : L.mem κ θ) :
    ∃ μ : L.Domain, L.IsInfiniteCardinal I w μ ∧ L.CardinalLessOrEqual I κ μ ∧ SubsetCover incl μ := by
  let k := ZF.modelsKP W
  let e := incl
  have hw : L.IsOmega w := by
    obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=t.real Z) real
    have eq : v = w := Subtype.ext ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1)
    exact eq ▸ hv.1
  have wc : SubsetCover e w := subsetCover_of_sequence_closure W Z e hw fun a af => by
    obtain ⟨b,_,eq⟩ := (e.full (t.real Z) a).mp ((real.2 a).mpr (fn0_function_l K af))
    exact ⟨b,eq⟩
  obtain ⟨id,hi,_⟩ := ZF.exists_identityBijection W I w
  have inf : L.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I W hw,id,hi⟩
  have o := th.1.mem lo
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) o with eq|wk|kw
  · exact ⟨w,inf,eq ▸ inf.2,wc⟩
  · obtain ⟨z,_,zw⟩ := hw.1.1
    have o' := (KP.kp_ord_image_l k K e.map e.inj e.full).mp o
    obtain ⟨G,gn,fn,onto⟩ := (gh_seed_norm_at_iff_internal_theta Z t o' ⟨z.val,o.transitive.memberSubset wk z zw⟩ th).mpr lo
    obtain ⟨P,pow,ps⟩ := gh_relative_power_ad Z real ad t.transitive (t.contains_right Z) gn o' fn.1.2 onto
    have cover : SubsetCover e κ := fun Y sub =>
      ⟨⟨Y,la_transitive_l S (ZF.models_kpi_l Z) t.transitive ps ((pow Y).mpr sub)⟩,rfl⟩
    obtain ⟨μ,⟨cm,b⟩,_⟩ := ZF.ordinalCardinal_existsUnique W I o
    obtain ⟨f,ff⟩ := b
    obtain ⟨g,gg⟩ := ZF.exists_inverseBijection W I ff
    obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection W I (o.transitive.memberSubset wk)
    exact ⟨μ,⟨cm,ZF.exists_compositionInjection W I ji gg.1⟩,⟨g,gg.1⟩,
      subsetCover_small W Z e cover ⟨f,ff.1⟩⟩
  · exact ⟨w,inf,ZF.exists_inclusionInjection W I ((hw.isOrdinal k).transitive.memberSubset kw),wc⟩

/- Capture a complete function space, not just each row on ground arguments. -/
private theorem funSpace (e : FullMap L M) {X Y P B : L.Domain}
    (prod : L.IsCartesianProduct I P X Y) (cover : SubsetCover e P)
    (space : L.IsFunctionSpace I B X Y) : M.IsFunctionSpace J (e.map B) (e.map X) (e.map Y) := by
  have pr : M.IsCartesianProduct J (e.map P) (e.map X) (e.map Y) := image_product_l e.map e.inj e.full prod
  intro s
  constructor
  · intro sb
    obtain ⟨a,ab,rfl⟩ := (e.full B s).mp sb
    exact image_function_l e.map e.inj e.full ((space a).mp ab)
  · intro fn
    let raw := fn0_of_function_l K fn
    obtain ⟨a,rfl⟩ := cover s (fun p ps => (pr p).mpr (raw.1 p ps))
    have af := (rq_fn_image_l W Z e.map e.inj e.full X Y a).mpr raw
    exact e.mem.mpr ((space a).mpr (fn0_function_l (ZF.modelsKP W) af))

set_option maxHeartbeats 1600000 in
theorem gh_ordinal_game_full_spaces {w κ θ F B D : L.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ)
    (lo : L.mem κ θ) (hist : Fseq_space_d I w κ F)
    (plays : L.IsFunctionSpace I B w κ) (strategies : L.IsFunctionSpace I D F κ) :
    Fseq_space_d J w.val κ.val F.val ∧ M.IsFunctionSpace J B.val w.val κ.val ∧
      M.IsFunctionSpace J D.val F.val κ.val := by
  let e := incl
  have hw : L.IsOmega w := by
    obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=t.real Z) real
    have eq : v = w := Subtype.ext ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1)
    exact eq ▸ hv.1
  obtain ⟨μ,inf,km,cap⟩ := carrierBudget Z t real ad th lo
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct W I w κ
  obtain ⟨Q,qr⟩ := ZF.exists_cartesianProduct W I F κ
  have nodes := ZF.fseq_bound_l I W hw inf km hist
  exact ⟨image_fseq_l W Z e.map e.inj e.full hw real.1 hist,
    funSpace Z t e pr (subsetCover_small W Z e cap (ZF.infinite_product_l I W hw inf inf.2 km pr)) plays,
    funSpace Z t e qr (subsetCover_small W Z e cap (ZF.infinite_product_l I W hw inf nodes km qr)) strategies⟩

/- The turn set is arbitrary, so the usual even/odd convention is included.
Cg_win_d quantifies over all legal plays and uses an actual strategy function
on all internal finite positions; moves on the other player's turns are ignored. -/
set_option maxHeartbeats 1600000 in
theorem gh_ordinal_game_winning_strategy {w κ θ F B turns P : L.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ) (lo : L.mem κ θ)
    (hist : Fseq_space_d I w κ F) (plays : L.IsFunctionSpace I B w κ) (side : Bool) :
    ∀ strategy : M.Domain, Cg_win_d J side w.val κ.val F.val turns.val B.val P.val strategy ↔
      ∃ s : L.Domain, s.val = strategy ∧ Cg_win_d I side w κ F turns B P s := by
  let e := incl
  obtain ⟨D,ds⟩ := ZF.exists_functionSpace W I F κ
  obtain ⟨_,_,ds'⟩ := gh_ordinal_game_full_spaces Z t real ad th lo hist plays ds
  have same (s : L.Domain) : Cg_win_d J side w.val κ.val F.val turns.val B.val P.val s.val ↔
      Cg_win_d I side w κ F turns B P s := by
    constructor
    · rintro ⟨fn,win⟩
      refine ⟨(rq_fn_image_l W Z e.map e.inj e.full F κ s).mpr fn,?_⟩
      intro f fb follow
      have law := image_follows_l W Z e.map e.inj e.full (ω:=w) (b:=side) (K:=turns) (σ:=s) ((plays f).mp fb).1.1
      exact win f.val fb (law.mpr follow)
    · rintro ⟨fn,win⟩
      refine ⟨(rq_fn_image_l W Z e.map e.inj e.full F κ s).mp fn,?_⟩
      intro f fb follows
      obtain ⟨g,gb,rfl⟩ := (e.full B f).mp fb
      have law := image_follows_l W Z e.map e.inj e.full (ω:=w) (b:=side) (K:=turns) (σ:=s) ((plays g).mp gb).1.1
      exact win g gb (law.mp follows)
  intro strategy
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := (e.full D strategy).mp ((ds' strategy).mpr (fn0_function_l K h.1))
    exact ⟨s,rfl,(same s).mp h⟩
  · rintro ⟨s,rfl,hs⟩
    exact (same s).mpr hs

/- Make the exact pullback of a payoff A along a play-interpretation π. It
is enough that π is a function, hence continuous pullbacks are included. -/
set_option maxHeartbeats 1700000 in
theorem gh_ordinal_pullback_determined {w κ θ F B turns π A₀ : L.Domain}
    (real : Baire_d J w.val R) (ad : AD_d J) (th : Theta I (t.real Z) θ) (lo : L.mem κ θ)
    (hist : Fseq_space_d I w κ F) (plays : L.IsFunctionSpace I B w κ)
    (interpret : L.IsSetFunctionFromTo I π B (t.real Z)) (sub : L.MemberSubset A₀ (t.real Z)) :
    ∃ P : L.Domain, (∀ f, L.mem f P ↔ L.mem f B ∧ ∃ x, L.mem x A₀ ∧ Rd_entry_d f x π) ∧
      (∀ f, M.mem f P.val ↔ Fn0_d w.val κ.val f ∧ ∃ x, M.mem x A₀.val ∧ Rd_entry_d f x π.val) ∧
      M.IsSetFunctionFromTo J π.val B.val R ∧ M.MemberSubset A₀.val R ∧
      ∀ side : Bool, (∃ s, Cg_win_d J side w.val κ.val F.val turns.val B.val P.val s) ↔
        ∃ s, Cg_win_d I side w κ F turns B P s := by
  let e := incl
  have BZF : L.Models ZF := W
  obtainₛ P,pay := ⟪f ∈ B | ∃ x ∈ A₀, rd_entry0_sat_l(f,x,π)⟫
  obtain ⟨D,ds⟩ := ZF.exists_functionSpace W I F κ
  obtain ⟨_,bp,_⟩ := gh_ordinal_game_full_spaces Z t real ad th lo hist plays ds
  have ed := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨P,pay,?_,image_function_l e.map e.inj e.full interpret,(image_subset_iff_l e.map e.inj e.full).mpr sub,?_⟩
  · intro f
    constructor
    · intro fp
      obtain ⟨a,ap,rfl⟩ := (e.full P f).mp fp
      obtain ⟨ab,x,xa,edge⟩ := (pay a).mp ap
      exact ⟨fn0_of_function_l K ((bp a.val).mp ab),x.val,xa,(ed a x π).mp edge⟩
    · rintro ⟨fn,x,xa,edge⟩
      obtain ⟨a,ab,rfl⟩ := (e.full B f).mp ((bp f).mpr (fn0_function_l K fn))
      obtain ⟨b,ba,rfl⟩ := (e.full A₀ x).mp xa
      exact e.mem.mpr ((pay a).mpr ⟨ab,b,ba,(ed a b π).mpr edge⟩)
  · intro side
    constructor
    · rintro ⟨s,win⟩
      obtain ⟨v,_,good⟩ := (gh_ordinal_game_winning_strategy Z t real ad th lo hist plays side s).mp win
      exact ⟨v,good⟩
    · rintro ⟨v,win⟩
      exact ⟨v.val,(gh_ordinal_game_winning_strategy Z t real ad th lo hist plays side v.val).mpr ⟨v,rfl,win⟩⟩

#print axioms gh_ordinal_game_full_spaces
#print axioms gh_ordinal_game_winning_strategy
#print axioms gh_ordinal_pullback_determined
end UltimateL.Intro.RankMarker
