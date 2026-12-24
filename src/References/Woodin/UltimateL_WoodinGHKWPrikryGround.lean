import UltimateL_WoodinGHKWPrikryNoCountable
import UltimateL_WoodinGHKWOrdinalSeed
import UltimateL_WoodinGHSConstructibleDegrees
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! In the actual exterior Prikry extension, its *old ground*, including all
of its sets and not just its reals, is exactly the first-order class
L(j(Y), R_ext) for the same hereditary ordinal parameter from the trace.
The original generator j(A) is decoded from j(Y) alone and the real
space; it is not an extra language constant. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Reduction
variable {M N : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate GhKWGround / ghKWGround_m (Y x) in M using J,Z.1,K :=
  ⟪∃ w R, baire_sat_l(w,R) ∧ GhSIn(Y,R,x)⟫

theorem gh_kw_ground_iff {w R Y T x : M.Domain} (real : Baire_d J w R)
    (s : Seed (M:=M) Y R T) : GhKWGround Z Y x ↔ La_d T x := by
  constructor
  · rintro ⟨v,r,b,hit⟩
    obtain rfl : v=w := b.1.eq_l Z.1 real.1
    obtain rfl : r=R := baire_unique_l J Z.1 b real
    exact (gh_s_in_iff Z s).mp hit
  · exact fun hit => ⟨w,R,real,(gh_s_in_iff Z s).mpr hit⟩

theorem gh_kw_baire_from_small_powers (W : N.Models ZF) (e : FullMap M N)
    {w R : M.Domain} (real : Baire_d J w R)
    (powers : ∀ I, M.CardinalLessOrEqual J I w → ∀ x : N.Domain,
      N.MemberSubset x (e.map I) → ∃ A, M.MemberSubset A I ∧ e.map A=x) :
    Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R) := by
  let j := kp_pair_l (ZF.modelsKP W)
  obtainₛ I,box := ⟪w × w⟫ using J
  obtainₛ m,identity := ⟪idₛ(w)⟫ using J
  have count := ZF.countable_product_l J Z real.1 ⟨m,identity.1⟩ ⟨m,identity.1⟩ box
  have eb : N.IsCartesianProduct j (e.map I) (e.map w) (e.map w) :=
    image_product_l e.map e.inj e.full box
  refine ⟨image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) real.1,fun x => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x',xr,rfl⟩ := (e.full R _).mp h
    exact KP.kp_function_from_to_image_l K (ZF.modelsKP W) e.map e.inj e.full ((real.2 _).mp xr)
  · intro funx
    have inside : N.MemberSubset x (e.map I) := by
      intro q qx
      obtain ⟨i,v,pair⟩ := funx.1.1 q qx
      have iv : N.PairMember j i v x := ⟨q,pair,qx⟩
      exact (eb q).mpr ⟨i,funx.input_mem_of_pairMember iv,v,funx.output_mem_of_pairMember iv,pair⟩
    obtain ⟨a,_,rfl⟩ := powers I count x inside
    exact e.mem.mpr ((real.2 a).mpr (fn0_function_l K
      ((rq_fn_image_l Z W e.map e.inj e.full w w a).mpr (fn0_of_function_l (ZF.modelsKP W) funx))))

theorem gh_kw_check_ground {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G) (e : FullMap M (extension_l M Z P O P G))
    (old : ∀ a, Gval_d M P O P G a (e.map a)) :
    let V := extension_l M Z P O P G
    ∀ v, V.IsOrdinal v ↔ ∃ a, M.IsOrdinal a ∧ e.map a=v := by
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨i,checks,_,_,ord⟩ := check_map_ordinals_l f.preorder Z gen bg
  have eq : i=e.map := funext fun a => (gval_check_map_l f.preorder Z gen bg i checks a (e.map a)).mp (old a)
  exact eq ▸ ord

include Z in
theorem gh_kw_full_packet_ground (W : N.Models ZF) (e : FullMap M N)
    (ord : ∀ v, N.IsOrdinal v ↔ ∃ a, M.IsOrdinal a ∧ e.map a=v)
    {w R Y A T : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R))
    (rd : GhKWDecoded Y R A) (s : Seed (M:=M) Y R T) (all : ∀ z, La_d T z) :
    GhKWDecoded (e.map Y) (e.map R) (e.map A) ∧
      (∀ y : N.Domain, GhKWGround W (e.map Y) y ↔ ∃ a : M.Domain, e.map a=y) := by
  have onto v (ov : N.IsOrdinal v) : ∃ a, e.map a=v := by
    obtain ⟨a,_,hit⟩ := (ord v).mp ov
    exact ⟨a,hit⟩
  have im : Im_d e.map := ⟨e.inj,e.full,onto⟩
  have target := s.image W Z im
  refine ⟨fun x => ⟨?_,?_⟩,fun x => (gh_kw_ground_iff W real target).trans ⟨?_,?_⟩⟩
  · intro xa
    obtain ⟨a,am,rfl⟩ := (e.full A x).mp xa
    obtain ⟨ar,hit⟩ := (rd a).mp am
    exact ⟨e.mem.mpr ar,(gh_packet_la_read_absolute W Z e onto).mp hit⟩
  · rintro ⟨xr,hit⟩
    obtain ⟨a,ar,rfl⟩ := (e.full R x).mp xr
    exact e.mem.mpr ((rd a).mpr ⟨ar,(gh_packet_la_read_absolute W Z e onto).mpr hit⟩)
  · rintro ⟨β,H,⟨bo,stage⟩,xh⟩
    obtain ⟨b,_,rfl⟩ := (ord β).mp bo
    obtain ⟨h,hstage⟩ := ja_value_exists_l T (ZF.models_kpi_l Z) b
    have eq := ja_value_unique_l (e.map T) (ZF.models_kpi_l W)
      (ja_value_image_l e.map e.inj e.full hstage) stage
    obtain ⟨a,_,ha⟩ := (e.full h x).mp (eq.symm ▸ xh)
    exact ⟨a,ha⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,h,⟨bo,stage⟩,ah⟩ := all a
    exact ⟨e.map b,e.map h,⟨(ord _).mpr ⟨b,bo,rfl⟩,ja_value_image_l e.map e.inj e.full stage⟩,
      e.mem.mpr ah⟩

theorem gh_kw_prikry_ground {w R D U S E P O Y A T : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (real : Baire_d J w R) (read : GhKWDecoded Y R A)
    (seed : Seed (M:=M) Y R T) (all : ∀ z, La_d T z)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G) :
    let V := extension_l M Z P O P G
    let W := preserves_zf_l f.preorder Z gen
    ∃ e : FullMap M V, (∀ a, Gval_d M P O P G a (e.map a)) ∧
      (∀ v, V.IsOrdinal v ↔ ∃ a, M.IsOrdinal a ∧ e.map a=v) ∧
      Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R) ∧
      GhKWDecoded (e.map Y) (e.map R) (e.map A) ∧
      ∀ x, GhKWGround W (e.map Y) x ↔ ∃ a : M.Domain, e.map a=x := by
  intro V W
  obtain ⟨e,old,powers⟩ := gh_kw_extension_small_powersets Z f cc gen
  have ord := gh_kw_check_ground Z f gen e old
  have same := gh_kw_baire_from_small_powers Z W e real powers
  exact ⟨e,old,ord,same,gh_kw_full_packet_ground Z W e ord same read seed all⟩

#print axioms gh_kw_baire_from_small_powers
#print axioms gh_kw_full_packet_ground
#print axioms gh_kw_prikry_ground
end UltimateL.Intro.RankMarker
