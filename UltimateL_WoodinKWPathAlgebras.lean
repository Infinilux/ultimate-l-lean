import UltimateL_WoodinKWTraceSample
import UltimateL_WoodinKWPathReals

/-! One Boolean algebra works simultaneously for the entire old
downward real trace of a genuine degree on this path, not just the
generators in that degree. Each old real is included at every
sufficiently late stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 570000
open LargeCardinal Pmax

variable {w D U S E P O Y R Ω T : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
local_alias "W" => preserves_zf_l f.preorder Z gen
local_alias "LJ" => kp_pair_l (ZF.modelsKP W)
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
    (im : Im_d j.map) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (upper : Baire_d LJ (j.map w) (j.map R)) (one : M.IsHartogsNumber J Ω w)
    (dom : GhKWDegrees Y R D) (cones : GhKWMartin Y R D U)
    (seed : Seed (M:=M) Y R T) (all : ∀ a, La_d T a)
    {p t : V.Domain} (pair : KPair_d V p (j.map Y) t) (ft : Fn0_d (j.map w) (j.map D) t)
    (path : ∀ i d, Rd_entry_d (j.map i) (j.map d) t ↔ GhKWPathRow (M:=M) G i d)

include cc old im real ad dc upper one dom cones seed all pair ft path in
theorem gh_kw_path_algebras {a : M.Domain} (ar : M.mem a R) :
    ∃ n, M.mem n w ∧ ∀ i, M.mem i w → ¬ M.mem i n →
    ∃ d X, Rd_entry_d (j.map i) (j.map d) t ∧ GhKWSample (M:=M) Y R d X ∧
      M.mem a X ∧ M.MemberSubset X R ∧ M.CardinalLessOrEqual J X w ∧ Ob_d p (j.map X) ∧
      GhKWPointAlgebra W (j.map w) p (j.map X) (j.map Ω) := by
  obtain ⟨n,nw,after⟩ := gh_kw_path_reals Z f gen real dom cones ar
  refine ⟨n,nw,fun i iw ni => ?_⟩
  obtain ⟨r,rg,s,H,d,h,hit⟩ := gh_kw_generic_coordinate Z f gen iw
  have row : GhKWPathRow (M:=M) G i d := ⟨r,rg,s,H,h,hit⟩
  have read := (path i d).mpr row
  obtain ⟨x,xr,label⟩ := (dom d).mp (gh_kw_path_domain Z f gen row).2
  obtain ⟨X,trace⟩ := gh_kw_trace_exists Z Y R x
  have sample := gh_kw_sample_of_trace Z xr label trace
  have refl := gh_kw_below_refl Z Y x
  have xd := (label x).mpr ⟨xr,refl,refl⟩
  obtain ⟨q,hq⟩ := J.total Y x
  have qa := (after i d row ni).2 x xd q hq
  have ax := (trace a).mpr ⟨ar,q,hq,oa_bracket_l.mp (ha_oa_l qa)⟩
  have small := gh_kw_trace_countable Z real ad dc trace
  have od := gh_kw_sample_od Z W j im seed all upper pair ft read sample
  exact ⟨d,X,read,sample,ax,fun z zx => ((trace z).mp zx).1,small,od,
    gh_kw_point_algebra Z f cc small gen j old real ad dc upper one od⟩

#print axioms gh_kw_path_algebras
end UltimateL.Intro.RankMarker
