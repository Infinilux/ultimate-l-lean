import UltimateL_WoodinGHOneSidedBoundary
import UltimateL_WoodinGHDecoderBelowOmegaTwo
import UltimateL_WoodinGHUnionTreeCut

/-! A least alphabet is taken by *internal* ordinal minimization. If a
single Suslin set fails to be co-Suslin, this alphabet is the largest
Suslin cardinal. This does not assert that an arbitrary non-SCS set
has a Suslin side. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ κ E A B p : M.Domain}

/-- κ is attained as an exact least Suslin width, and the whole Suslin
pointclass, not just a family of marked successes, has width at most κ. -/
def GhSTGreatest (w R κ : M.Domain) : Prop :=
  M.IsInfiniteCardinal J w κ ∧
  (∃ A, M.MemberSubset A R ∧ GhOrdinaryProjection Z w κ A ∧
    ∀ i, M.mem i κ → ¬ GhOrdinaryProjection Z w i A) ∧
  ∀ i, M.IsOrdinal i → ∀ B, M.MemberSubset B R → GhOrdinaryProjection Z w i B →
    GhOrdinaryProjection Z w κ B

/-- Retain the exact target alphabet κ in a continuous pullback. The
additional digit used to check the image is paired with its κ-letter
and then recoded through an *internal* injection ω × κ ↪ κ. -/
theorem gh_st_same_alphabet (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (ar : M.MemberSubset A R) (red : Reduces (M:=M) w R A B)
    (tree : GhOrdinaryProjection Z w κ B) : GhOrdinaryProjection Z w κ A := by
  obtain ⟨F,map,read⟩ := red
  have pre : GhOrdinalPreimage (M:=M) R B F A := by
    refine ⟨ar,?_⟩
    intro x xr
    constructor
    · intro xa
      obtain ⟨u,ur,xu⟩ := map.1.2.1 x xr
      exact ⟨u,(read x xr u ur xu).mp xa,xu⟩
    rintro ⟨u,ub,xu⟩
    exact (read x xr u (map.1.bound_l xu).2 xu).mpr ub
  obtain ⟨Q,H,T,pair,fs,_,proj⟩ := tree
  have size : M.CardinalLessOrEqual J Q κ :=
    ZF.infinite_product_l J Z real.1 inf inf.2 (ZF.exists_inclusionInjection Z J (fun _ => id)) pair
  exact gh_projection_alphabet_injection Z real.1 size
    (gh_ordinal_pullback_tree Z real real.2 (gh_baire_ordinal_continuous Z real map)
      pre pair fs proj)

theorem gh_st_least_width (real : Baire_d J w R) (th : Theta J R θ)
    (op : M.IsOrdinal p) (tree : GhOrdinaryProjection Z w p E) :
    ∃ κ, M.mem κ θ ∧ M.IsCardinal J κ ∧ GhOrdinaryProjection Z w κ E ∧
      ∀ i, M.mem i κ → ¬ GhOrdinaryProjection Z w i E := by
  obtain ⟨q,qt,t⟩ := gh_small_suslin_projection Z real th op tree
  let φ : UnarySchema 2 := ⟨closedₛ ghParameterProjection_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => E),fun _ => w⟩
  have sat (i) : φ.denote ρ i ↔ GhOrdinaryProjection Z w i E := by
    simp only [φ,schema_eval,ghParameterProjection_sat_l Z]
    rfl
  obtain ⟨κ,ok,hk,min⟩ := ZF.ordinal_min_l Z φ ρ (th.1.mem qt) ((sat q).mpr t)
  have low i (ik : M.mem i κ) (u : GhOrdinaryProjection Z w i E) := min i ik ((sat i).mpr u)
  have tκ := (sat κ).mp hk
  have kt : M.mem κ θ := by
    rcases KP.ordinal_trichotomy_l K ok (th.1.mem qt) with eq|lt|gt
    · exact eq.symm ▸ qt
    · exact th.1.transitive q qt κ lt
    exact (low q gt t).elim
  refine ⟨κ,kt,⟨ok,?_⟩,tκ,low⟩
  intro i ik eq
  obtain ⟨f,bij⟩ := eq.symm Z J
  exact low i ik (gh_projection_alphabet_injection Z real.1 ⟨f,bij.1⟩ tκ)

/-- No trace, AD⁺ scale hypothesis, or prior universal tree is used
here. The failure of SCS is paired with a genuinely positive tree. -/
theorem gh_st_largest_of_asymmetric (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (er : M.MemberSubset E R) (op : M.IsOrdinal p)
    (tree : GhOrdinaryProjection Z w p E) (miss : ¬ GhTwoSuslin Z w R E) :
    ∃ κ, M.mem κ θ ∧ GhSTGreatest Z w R κ := by
  obtain ⟨κ,kt,card,tk,min⟩ := gh_st_least_width Z real th op tree
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨U,un⟩ := gh_parameter_universe Z real idx
  have wk : M.mem w κ := by
    have small (le : M.MemberSubset κ w) : False := by
      have tw := gh_projection_alphabet_injection Z real.1 (ZF.exists_inclusionInjection Z J le) tk
      have eu := gh_union_one_tree Z real idx ad dc th un (real.1.isOrdinal K)
        (gh_union_omega Z real idx ad dc th un) er tw
      exact miss ((gh_union_two_suslin_iff Z real idx ad dc un).mp ⟨eu,er⟩)
    rcases KP.ordinal_trichotomy_l K card.1 (real.1.isOrdinal K) with eq|lt|gt
    · exact (small (eq ▸ fun _ => id)).elim
    · exact (small ((real.1.isOrdinal K).transitive.memberSubset lt)).elim
    exact gt
  have inf : M.IsInfiniteCardinal J w κ :=
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset wk)⟩
  refine ⟨κ,kt,inf,⟨E,er,tk,min⟩,?_⟩
  intro i oi Y yr sy
  apply gh_st_same_alphabet Z real inf yr _ tk
  obtain ⟨C,cm⟩ := cm_exists_l K R E
  have cr : M.MemberSubset C R := fun z h => ((cm z).mp h).1
  refine (unary_wadge_semilinearity_of_ad Z real ad E Y C er yr cm).resolve_right ?_
  intro r
  obtain ⟨β,bt,neg⟩ := gh_suslin_of_reduces Z real th cr r oi sy
  exact miss ⟨er,C,κ,β,cm,card.1,tk,th.1.mem bt,neg⟩

#print axioms gh_st_same_alphabet
#print axioms gh_st_least_width
#print axioms gh_st_largest_of_asymmetric
end UltimateL.Intro.RankMarker
