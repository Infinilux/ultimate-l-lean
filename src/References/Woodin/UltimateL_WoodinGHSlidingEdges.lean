import UltimateL_WoodinGHSlidingTile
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

/-- The bound concerns internal sequences of old real sets. No
choice of an external enumeration or a rank map in U is intended. -/
def GhSlideBound (w R U : M.Domain) : Prop :=
  ∀ V, M.IsSetFunctionFromTo J V w U →
    (∀ i Y, Rd_entry_d i Y V → M.MemberSubset Y R) →
    ∃ B, M.mem B U ∧ ∀ i Y, Rd_entry_d i Y V → EitherReduces (M:=M) w R Y B

set_predicate GhSlideLine / ghSlideLine_m (w R f g z H Q i c) in M :=
  ⟪∃ j ∈ w, GhSlideTile(w,R,f,g,z,H,Q,i,j,c)⟫

include Z in
set_option maxHeartbeats 910000 in
theorem gh_sliding_stripe
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (zw : M.mem z w)
    (seed : Seed (M:=M) A R S) (up : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (all : M.MemberSubset R H)
    (names : GhSlideNames Z w R U H Q) (bound : GhSlideBound Z w R U) (iw : M.mem i w) :
    ∃ D, M.mem D U ∧ ∀ c, M.mem c D ↔ M.mem c R ∧ GhSlideLine w R f g z H Q i c := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z up tu su ready
  obtainₛ (point) V,vf,read := ⟪j ∈ w ↦ Y ∈ U |
    ∀ c, c ∈ Y ↔ c ∈ R ∧ GhSlideTile(w,R,f,g,z,H,Q,i,j,c)⟫ using J
  case value =>
    intro j jw
    obtain ⟨Y,yu,law⟩ := gh_sliding_tile Z real idx zw lim seed.transitive up
      (tu S su R rs) all names iw jw
    exact ⟨Y,yu,law,fun T rt => Z.1.eq_of_same_members Y T fun c => (law c).trans (rt c).symm⟩
  obtain ⟨B,bu,below⟩ := bound V vf (fun j Y jy c cy => ((((read j Y).mp jy).2 c).mp cy).1)
  obtainₛ D,cut := ⟪c ∈ R | GhSlideLine(w,R,f,g,z,H,Q,i,c)⟫
  refine ⟨D,gh_ready_countable_union_of_common_bound Z real dc idx seed tu su ready bu vf
    (fun c h => ((cut c).mp h).1) ?_ below,cut⟩
  intro c
  rw [cut]
  constructor
  · rintro ⟨cr,j,jw,tile⟩
    obtain ⟨Y,_,jy⟩ := vf.2.2 j jw
    exact ⟨j,Y,jw,jy,(((read j Y).mp jy).2 c).mpr ⟨cr,tile⟩⟩
  · rintro ⟨j,Y,jw,jy,cy⟩
    obtain ⟨cr,h⟩ := (((read j Y).mp jy).2 c).mp cy
    exact ⟨cr,j,jw,h⟩

include Z in
set_option maxHeartbeats 980000 in
/-- Two successive ambient countable unions suffice: the sets of
entries of each block, then each strip, are individually in U. -/
theorem gh_sliding_edges
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (zw : M.mem z w)
    (seed : Seed (M:=M) A R S) (up : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (all : M.MemberSubset R H)
    (names : GhSlideNames Z w R U H Q) (bound : GhSlideBound Z w R U)
    (chart : ∀ a y, Rd_entry_d a y D ↔ M.mem a R ∧ GhSlideAt w R f g z Q a y)
    (fn : M.IsSetFunctionFromTo J D R H)
    (er : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b y t, Rd_entry_d a y D → Rd_entry_d b t D → (Rd_entry_d a b P ↔ M.mem y t)) :
    M.mem E U := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtainₛ (point) V,vf,lines := ⟪i ∈ w ↦ Y ∈ U |
    ∀ c, c ∈ Y ↔ c ∈ R ∧ GhSlideLine(w,R,f,g,z,H,Q,i,c)⟫ using J
  case value =>
    intro i iw
    obtain ⟨Y,yu,law⟩ := gh_sliding_stripe Z real idx dc zw seed up su ready all names bound iw
    exact ⟨Y,yu,law,fun T rt => Z.1.eq_of_same_members Y T fun c => (law c).trans (rt c).symm⟩
  obtain ⟨B,bu,below⟩ := bound V vf (fun i Y iy c cy => ((((lines i Y).mp iy).2 c).mp cy).1)
  refine gh_ready_countable_union_of_common_bound Z real dc idx seed tu su ready bu vf er ?_ below
  intro c
  constructor
  · intro ce
    have cr := er c ce
    obtain ⟨a,b,af,bf,ab⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
    have ar := (real.2 a).mpr (fn0_function_l K af)
    have br := (real.2 b).mpr (fn0_function_l K bf)
    obtain ⟨y,yh,ay⟩ := fn.2.2 a ar
    obtain ⟨t,th,bt⟩ := fn.2.2 b br
    obtain ⟨_,i,iw,F,ig,fa⟩ := (chart a y).mp ay
    obtain ⟨_,j,jw,G,jg,gb⟩ := (chart b t).mp bt
    obtain ⟨Y,_,iy⟩ := vf.2.2 i iw
    have yt := (edge a b y t ay bt).mp ((read a b).mpr ⟨ar,br,c,ab,ce⟩)
    exact ⟨i,Y,iw,iy,(((lines i Y).mp iy).2 c).mpr
      ⟨cr,j,jw,F,G,ig,jg,a,ar,b,br,y,yh,t,th,ab,fa,gb,yt⟩⟩
  · rintro ⟨i,Y,iw,iy,cy⟩
    obtain ⟨_,j,jw,F,G,ig,jg,a,ar,b,br,y,_,t,_,ab,fa,gb,yt⟩ := (((lines i Y).mp iy).2 c).mp cy
    have ay := (chart a y).mpr ⟨ar,i,iw,F,ig,fa⟩
    have bt := (chart b t).mpr ⟨br,j,jw,G,jg,gb⟩
    obtain ⟨_,_,d,ad,de⟩ := (read a b).mp ((edge a b y t ay bt).mpr yt)
    exact gh_pair_unique Z idx (fn0_of_function_l K ((real.2 a).mp ar))
      (fn0_of_function_l K ((real.2 b).mp br)) ad ab ▸ de

#print axioms gh_sliding_stripe
#print axioms gh_sliding_edges
end UltimateL.Intro.RankMarker
