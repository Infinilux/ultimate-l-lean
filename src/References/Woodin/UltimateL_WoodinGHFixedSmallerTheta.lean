import UltimateL_WoodinGHFixedSmallerRows
import UltimateL_WoodinGHReflectingRanks
import UltimateL_WoodinGHPointInstructions

/-!
Bounds for theta of every smaller same-real model.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β η Y₁ W₀ I f g z : M.Domain}
variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "l" => kp_pair_l k
variable {v r p j h u : N.Domain} (real : Baire_d J (e.map v) (e.map r)) (low : Baire_d l v r)
    (ad : AD_d J) (ar : M.MemberSubset A (e.map r)) (out : ∀ D, e.map D ≠ A)
    (seed : Seed (M:=M) A (e.map r) S) (tu : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su)


include Z in
theorem gh_fixed_rank_rows (η F R : M.Domain) :
    ∃ C, ∀ x y, M.mem x R → M.mem y R →
      (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y) := by
  obtainₛ C,_rel,cr := ⟪x,y ∈ R | GhRankLt(η,F,x,y)⟫ using J
  exact ⟨C, fun x y xr yr => (cr x y).trans ((and_iff_right xr).trans (and_iff_right yr))⟩

include W Z in
theorem gh_fixed_rank_move (j h x y : N.Domain) :
    GhRankLt (M:=N) j h x y ↔ GhRankLt (M:=M) (e.map j) (e.map h) (e.map x) (e.map y) := by
  have move a b := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 a b h
  constructor
  · rintro ⟨a,aj,xa,b,bj,yb,ab⟩
    exact ⟨e.map a,e.mem.mpr aj,(move x a).mp xa,e.map b,e.mem.mpr bj,(move y b).mp yb,e.mem.mpr ab⟩
  rintro ⟨a,aj,xa,b,bj,yb,ab⟩
  obtain ⟨i,ij,rfl⟩ := (e.full j a).mp aj
  obtain ⟨k',kj,rfl⟩ := (e.full j b).mp bj
  exact ⟨i,ij,(move x i).mpr xa,k',kj,(move y k').mpr yb,e.mem.mp ab⟩

include real low ad ar out seed tu ready in
/-- The surjection in the smaller universe need not be in the carrier.
Its strict rank graph on the reals is represented there. -/
theorem gh_fixed_smaller_rank (j h : N.Domain) :
    ∃ C, M.mem C U ∧ ∀ x y, M.mem x (e.map r) → M.mem y (e.map r) →
      (Rd_entry_d x y C ↔ GhRankLt (M:=M) (e.map j) (e.map h) x y) := by
  obtain ⟨c,cmp⟩ := gh_fixed_rank_rows W j h r
  obtain ⟨C,cu,read⟩ := gh_fixed_smaller_real_rows Z W e real low ad ar out seed tu su ready c
  refine ⟨C,cu,?_⟩
  intro a b ar' br'
  obtain ⟨x,xr,rfl⟩ := (e.full r a).mp ar'
  obtain ⟨y,yr,rfl⟩ := (e.full r b).mp br'
  exact (read _ _ ar' br').trans ((image_entry_iff_l e.map e.inj e.full
    (KP.exists_pair k) Z.1 x y c).symm.trans ((cmp x y xr yr).trans (gh_fixed_rank_move Z W e j h x y)))

include real low ad ar out seed tu ready in
/-- A single bound on the rank graphs in the carrier bounds the theta
of every same-real inner model omitting the original generator. -/
theorem gh_fixed_smaller_theta (th : Theta l r j) (ob : M.IsOrdinal b)
    (bound : ∀ η F C, M.IsOrdinal η →
      M.IsSetFunctionFromTo J F (e.map r) η → M.IsSetSurjectiveOnto J F (e.map r) η → M.mem C U →
      (∀ x y, M.mem x (e.map r) → M.mem y (e.map r) →
        (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) → M.mem η b) :
    M.MemberSubset (e.map j) b := by
  intro a aj
  obtain ⟨i,ij,rfl⟩ := (e.full j a).mp aj
  obtain ⟨η,F,oe,_,ie,fn,onto⟩ := gh_seed_norm W low th ij
  have om := (KP.kp_ord_image_l k K e.map e.inj e.full).mp oe
  have fm := KP.kp_function_from_to_image_l k K e.map e.inj e.full fn
  have sur := Wadge.move_onto W Z e.inj e.full onto
  obtain ⟨C,cu,read⟩ := gh_fixed_smaller_rank Z W e real low ad ar out seed tu su ready η F
  have eb := bound _ _ C om fm sur cu read
  rcases ie with rfl|h
  · exact eb
  exact ob.transitive _ eb _ (e.mem.mpr h)

#print axioms gh_fixed_smaller_rank
#print axioms gh_fixed_smaller_theta

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
