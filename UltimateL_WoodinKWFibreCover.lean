import UltimateL_WoodinKWFibreRead
import UltimateL_WoodinGHLarsonThinPowersets

/-! A single ground-countable family covers all members of an arbitrary
ordinal-indexed exterior family of subsets of one ground-countable I.
We do not assume that the sequence itself is old, or appeal to absence
of new reals to obtain the bound. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 650000
open LargeCardinal Pmax

set_predicate GhKWFibreEscape / ghKWFibreEscape_m (F X k) in M using Z.1 :=
  ⟪∃ y, rd_entry0_sat_l(k,y,F) ∧ y ∉ X⟫

include Z in
theorem gh_kw_first_escape {F X L A : M.Domain} (ol : M.IsOrdinal L) (fn : Fn0_d L A F)
    {k y : M.Domain} (ky : Rd_entry_d k y F) (ny : ¬ M.mem y X) :
    ∃ z, M.mem z A ∧ ¬ M.mem z X ∧ ∀ i, GhKWFirstBit (M:=M) F X i ↔ M.mem i z := by
  let φ : UnarySchema 2 := ⟨closedₛ ghKWFibreEscape_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun j => [F,X].get j,fun _ => F⟩
  have sat u : φ.denote ρ u ↔ GhKWFibreEscape (M:=M) F X u := by
    simp only [φ,schema_eval,ghKWFibreEscape_sat_l Z]
    rfl
  obtain ⟨m,_,hm,least⟩ := ZF.ordinal_min_l Z φ ρ (ol.mem (fn.bound_l ky).1) ((sat k).mpr ⟨y,ky,ny⟩)
  obtain ⟨z,mz,nz⟩ := (sat m).mp hm
  refine ⟨z,(fn.bound_l mz).2,nz,gh_kw_first_bit_at Z ol fn mz nz ?_⟩
  intro j jm a ja
  exact Classical.byContradiction fun na => least j jm ((sat j).mpr ⟨a,ja,na⟩)

include Z in
theorem gh_kw_fibre_cut_countable {w R q I X : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (small : M.CardinalLessOrEqual J I w) (cut : GhKWFibreCut (M:=M) q I X) :
    M.CardinalLessOrEqual J X w := by
  obtain ⟨_,_,wo,_⟩ := gh_larson_od_syntax_order_exists_unique Z
    (fun z (zx : M.mem z X) => ((cut z).mp zx).2)
  obtain ⟨α,ty,_⟩ := ZF.wellOrderType_existsUnique Z J wo
  have oa := Structure.IsWellOrderType.isOrdinal Z J wo ty
  obtain ⟨h,bij⟩ := Structure.IsWellOrderType.equinumerous Z J wo ty
  exact gh_larson_AD_wellorderable_real_codes_countable Z real ad dc oa ⟨h,bij.1⟩
    (gh_larson_thin_power_into_reals Z real small (fun z zx => ((cut z).mp zx).1))

variable {w D U S E P O I : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
include f cc small gen old

theorem gh_kw_fibre_cover {F L A : V.Domain} (ol : V.IsOrdinal L) (fn : Fn0_d L A F)
    (sub : ∀ z, V.mem z A → V.MemberSubset z (j.map I)) :
    ∃ q X, GhKWFibreCut (M:=M) q I X ∧
      ∀ k z, Rd_entry_d k z F → V.mem z (j.map X) := by
  let W := preserves_zf_l f.preorder Z gen
  obtain ⟨q,X,B,cut,bx,read⟩ := gh_kw_fibre_read Z f cc small gen j old F
  refine ⟨q,X,cut,fun k y ky => ?_⟩
  apply Classical.byContradiction
  intro ny
  obtain ⟨z,za,nz,law⟩ := gh_kw_first_escape W ol fn ky ny
  have eq : j.map B = z := by
    apply W.1.eq_of_same_members
    intro u
    constructor
    · intro ub
      obtain ⟨i,ib,rfl⟩ := (j.full B u).mp ub
      exact (law _).mp ((read i (((cut B).mp bx).1 _ ib)).mp ib)
    · intro uz
      obtain ⟨i,ii,rfl⟩ := (j.full I u).mp (sub z za u uz)
      exact j.mem.mpr ((read i ii).mpr ((law _).mpr uz))
  exact nz (eq ▸ j.mem.mpr bx)

theorem gh_kw_fibre_countable_cover {R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) {F L A : V.Domain} (ol : V.IsOrdinal L) (fn : Fn0_d L A F)
    (sub : ∀ z, V.mem z A → V.MemberSubset z (j.map I)) :
    ∃ X, M.CardinalLessOrEqual J X w ∧ (∀ z, M.mem z X → M.MemberSubset z I) ∧
      ∀ k z, Rd_entry_d k z F → V.mem z (j.map X) := by
  obtain ⟨_,X,cut,cover⟩ := gh_kw_fibre_cover Z f cc small gen j old ol fn sub
  exact ⟨X,gh_kw_fibre_cut_countable Z real ad dc small cut,fun z zx => ((cut z).mp zx).1,cover⟩

#print axioms gh_kw_first_escape
#print axioms gh_kw_fibre_cut_countable
#print axioms gh_kw_fibre_cover
#print axioms gh_kw_fibre_countable_cover
end UltimateL.Intro.RankMarker
