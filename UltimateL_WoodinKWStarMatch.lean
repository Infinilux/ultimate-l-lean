import UltimateL_WoodinKWStandardStar
import UltimateL_WoodinKWRealSquare
import UltimateL_WoodinKWCoherent

/-!
The bounded stages map back to M; the full collapse extension and M
are compared in V.  It suffices to commute on check names. No closure
or preservation of reals is needed of the further extension V.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1240000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.ProductLevy

include Z
theorem gh_kw_star_match {v δ K₁ P S : N.Domain} {G : N.Domain → Prop}
    {V : Structure.{0}} (ZV : V.Models ZF)
    (u : FullMap M V) (k : FullMap (extension_l N W P S P G) V)
    (old : ∀ b y,Gval_d N P S P G b y → k.map y = u.map (e.map b))
    (hw : N.IsOmega v) (od : N.IsOrdinal δ) (hi : Levy W v δ K₁ P S)
    {R : M.Domain} (real : Baire_d J (e.map v) R)
    (data : GhKWCoherent C e v δ P S R G) :
    let E := extension_l N W P S P G
    ∃ Rₑ, (∀ x,E.mem x Rₑ ↔ StandardRStar W v δ P S G x) ∧ k.map Rₑ = u.map R := by
  intro E
  have g := data.generic
  obtain ⟨Rₑ,star⟩ := gh_kw_standard_star C hw od hi g
  refine ⟨Rₑ,star,ZV.1.eq_of_same_members _ _ ?_⟩
  intro y
  rw [k.full,u.full]
  constructor
  · rintro ⟨a,ar,rfl⟩
    obtain ⟨α,K₀,Q,T,ad,lo,gu,hit⟩ := (star a).mp ar
    obtain ⟨_,j,keep⟩ := levy_step C lo hi (od.mem ad) (od.transitive α ad) hw g
    obtain ⟨l,fix⟩ := data.stages α K₀ Q T ad lo
    obtain ⟨z,ν,own,fn,eq⟩ := (born_iff W keep a).mp hit
    have za := preserves_zf_l (Levy.poset W lo) W gu
    have out := image_fn0_weak_l (ZF.modelsKP za) Z.1 l.map l.inj l.full fn
    rw [fix v ν own] at out
    exact ⟨l.map z,(real.2 _).mpr (fn0_function_l K out),
      (gh_kw_real_square C e ZV.1 u k old (Levy.poset W lo) gu l fix keep own fn).symm.trans
        (congrArg k.map eq)⟩
  · rintro ⟨x,xr,rfl⟩
    obtain ⟨α,K₀,Q,T,ad,lo,l,fix,z,lz⟩ := data.reals x xr
    obtain ⟨gu,j,keep⟩ := levy_step C lo hi (od.mem ad) (od.transitive α ad) hw g
    have za := preserves_zf_l (Levy.poset W lo) W gu
    obtain ⟨q,qg⟩ := gu.inhabited
    obtain ⟨i,ic,_,_⟩ := check_map_l (Levy.poset W lo) W gu qg
    have own := (gval_check_map_l (Levy.poset W lo) W gu qg i ic v (i v)).mpr rfl
    have fn : Fn0_d (i v) (i v) z := by
      apply (image_fn0_weak_iff_l (ZF.modelsKP za) Z.1 l.map l.inj l.full).mpr
      rw [fix v _ own,lz]
      exact fn0_of_function_l K ((real.2 x).mp xr)
    exact ⟨j z,(star _).mpr ⟨α,K₀,Q,T,ad,lo,gu,(born_iff W keep _).mpr ⟨z,i v,own,fn,rfl⟩⟩,
      (gh_kw_real_square C e ZV.1 u k old (Levy.poset W lo) gu l fix keep own fn).trans
        (congrArg u.map lz)⟩

#print axioms gh_kw_star_match
end UltimateL.Intro.RankMarker
