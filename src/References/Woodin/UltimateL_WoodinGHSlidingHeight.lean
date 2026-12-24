import UltimateL_WoodinGHSlidingTest
import UltimateL_WoodinGHSignedExitUnion
import UltimateL_WoodinWadgeOrdinalQuotient
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ : M.Domain}

/-- The cut is taken in the ambient, actual strict Wadge ranking. -/
def GhSlideHeight (w R U ζ : M.Domain) : Prop :=
  ∃ P α W, RankedWadge (D:=M) w R P α W ∧ M.mem ζ α ∧
    ∀ Y ρ, Rd_entry_d Y ρ W → (M.mem Y U ↔ M.mem ρ ζ)

include Z in
set_option maxHeartbeats 850000 in
/-- The first degree omitted by a ready level is the height of
exactly its real part, not merely a cofinal subfamily. -/
theorem gh_sliding_height
    (real : Baire_d J w R) (ad : AD_d J) (finite : Fseq_space_d J w w I)
    (mn : GhDegreeMinimum Z R I)
    (seed : Seed (M:=M) A R S) (tu : M.TransitiveSet U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (er : M.MemberSubset E R) (out : ¬ M.mem E U) :
    ∃ ζ, GhSlideHeight (M:=M) w R U ζ := by
  have semi := unary_wadge_semilinearity_of_ad Z real ad
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,W,rw⟩ := ranked_wadge_of_internal_minima Z real semi pow
    (gh_wadge_minimal_of_degree_minimum Z real finite pow mn)
  obtain ⟨δ,da,ed⟩ := rw.2.2.1.2.1 E ((pow E).mpr er)
  obtainₛ V,cut := ⟪ρ ∈ α | ∃ Y ∈ P, rd_entry0_sat_l(Y,ρ,W) ∧ Y ∉ U⟫
  obtain ⟨ζ,zv,first⟩ := KP.mem_minimal_exists_d K
    ⟨δ,(cut δ).mpr ⟨da,E,(pow E).mpr er,ed,out⟩⟩
  obtain ⟨za,B,bp,bz,miss⟩ := (cut ζ).mp zv
  have br := (pow B).mp bp
  refine ⟨ζ,P,α,W,rw,za,?_⟩
  intro Y ρ yr
  obtain ⟨yp,ra⟩ := rw.2.2.1.bound_l yr
  refine ⟨fun yu => ?_,fun rz => Classical.byContradiction (fun bad =>
    first ρ ((cut ρ).mpr ⟨ra,Y,yp,yr,bad⟩) rz)⟩
  have strict := gh_wadge_strict_of_not_reverse Z real finite semi ((pow Y).mp yp) br
    (fun le => miss (gh_ready_under_signed_map Z real finite seed tu su ready yu br le))
  exact (rw.2.2.2.2 Y yp B bp ρ ra ζ za yr bz).mp strict

include Z in
set_option maxHeartbeats 1080000 in
/-- An internal omega sequence with no old signed upper bound gives
a genuine countably cofinal set of ordinals in the exact height. -/
theorem gh_sliding_height_cof
    (real : Baire_d J w R) (ad : AD_d J) (finite : Fseq_space_d J w w I)
    (height : GhSlideHeight (M:=M) w R U ζ) (no : ¬ GhSlideBound Z w R U) :
    M.IsCofinality J w ζ := by
  obtain ⟨P,α,W,rw,za,cut⟩ := height
  have semi := unary_wadge_semilinearity_of_ad Z real ad
  have oz := rw.2.1.mem za
  have problem : ∃ V, M.IsSetFunctionFromTo J V w U ∧
      (∀ i Y, Rd_entry_d i Y V → M.MemberSubset Y R) ∧
      ¬ ∃ B, M.mem B U ∧ ∀ i Y, Rd_entry_d i Y V → EitherReduces (M:=M) w R Y B := by
    apply Classical.byContradiction
    exact fun n => no (fun V vf vr => Classical.byContradiction (fun bad => n ⟨V,vf,vr,bad⟩))
  obtain ⟨V,vf,vr,bad⟩ := problem
  obtainₛ (point) F,ff,read := ⟪i ∈ w ↦ ρ ∈ ζ |
    ∃ Y, rd_entry0_sat_l(i,Y,V) ∧ rd_entry0_sat_l(Y,ρ,W)⟫ using J
  case value =>
    intro i iw
    obtain ⟨Y,yu,iy⟩ := vf.2.2 i iw
    obtain ⟨ρ,_,yr⟩ := rw.2.2.1.2.1 Y ((rw.1 Y).mpr (vr i Y iy))
    refine ⟨ρ,(cut Y ρ yr).mp yu,⟨Y,iy,yr⟩,?_⟩
    rintro σ ⟨B,ib,bs⟩
    obtain rfl := vf.1.2 i _ _ iy ib
    exact (fn0_function_l K rw.2.2.1).1.2 Y ρ σ yr bs
  obtainₛ D,range := ⟪ranₛ(F)⟫ via ff
  have small : M.CardinalLessOrEqual J D w :=
    ZF.ordinal_image_bound_l J Z (real.1.isOrdinal K) (ZF.exists_inclusionInjection Z J (fun _ => id))
      ⟨ff.1,ff.2.1,fun i iw => (ff.2.2 i iw).imp fun r e => ⟨(range r).mpr ⟨i,e.2⟩,e.2⟩⟩
      (fun r hr => ((range r).mp hr).imp fun _ e => ⟨ff.input_mem_of_pairMember e,e⟩)
  have sub : M.MemberSubset D ζ := by
    intro ρ rd
    obtain ⟨i,ir⟩ := (range ρ).mp rd
    exact ff.output_mem_of_pairMember ir
  have un ρ : M.mem ρ ζ ↔ ∃ σ, M.mem σ D ∧ M.mem ρ σ := by
    refine ⟨fun rz => ?_,fun ⟨σ,sd,lt⟩ => oz.transitive σ (sub σ sd) ρ lt⟩
    apply Classical.byContradiction
    intro missed
    have ra := rw.2.1.transitive ζ za ρ rz
    obtain ⟨B,bp,br⟩ := rw.2.2.2.1 ρ ra
    refine bad ⟨B,(cut B ρ br).mpr rz,?_⟩
    intro i Y iy
    have yr := vr i Y iy
    have yp := (rw.1 Y).mpr yr
    obtain ⟨σ,sa,ys⟩ := rw.2.2.1.2.1 Y yp
    have iw := vf.input_mem_of_pairMember iy
    apply Classical.byContradiction
    intro fail
    have strict := gh_wadge_strict_of_not_reverse Z real finite semi ((rw.1 B).mp bp) yr
      (fun le => fail ((gh_signed_iff_either_reduces Z real finite yr).mp le))
    exact missed ⟨σ,(range σ).mpr ⟨i,(read i σ).mpr ⟨iw,Y,iy,ys⟩⟩,
      (rw.2.2.2.2 B bp Y yp ρ ra σ sa br ys).mp strict⟩
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨d,dz,_⟩ := ff.2.2 z zw
  have lim : M.IsLimitOrdinal ζ := ⟨oz,⟨d,dz⟩,fun ρ rz => by
    obtain ⟨σ,sd,lt⟩ := (un ρ).mp rz
    exact ⟨σ,sub σ sd,lt⟩⟩
  exact (ZF.cf_omega_countable_l J Z real.1).mpr ⟨D,⟨lim,sub,un⟩,small⟩

#print axioms gh_sliding_height
#print axioms gh_sliding_height_cof
end UltimateL.Intro.RankMarker
