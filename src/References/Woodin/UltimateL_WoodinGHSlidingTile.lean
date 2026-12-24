import UltimateL_WoodinGHSlidingMarked
import UltimateL_WoodinGHReadyCountableUnion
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

set_predicate GhSlideTile / ghSlideTile_m (w R f g z H Q i j c) in M :=
  ⟪∃ F G, rd_entry0_sat_l(i,F,Q) ∧ rd_entry0_sat_l(j,G,Q) ∧
    GhSlideEdge(w,R,f,g,z,i,j,F,G,H,H,c)⟫

include Z in
private theorem gh_sliding_partial_range
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (fn : M.IsSetFunctionFromTo J F R T)
    (rx : M.MemberSubset R X) (tx : M.MemberSubset T X)
    (rd : GhSlidePartial w R f g z i F a y) : M.mem y X := by
  rcases (gh_sliding_partial_iff Z ..).mp rd with ⟨yr,_⟩|⟨_,_,_,_,_,_,_,_,_,by'⟩|⟨_,_,eq⟩
  · exact rx y yr
  · exact tx y (fn.output_mem_of_pairMember by')
  · exact eq.symm ▸ rx f ((real.2 f).mpr (fn0_function_l K idx.fst))

include Z in
set_option maxHeartbeats 920000 in
/-- A single block uses only two old graphs. For literal names, the
bounding set for each side also contains the reals. A common transitive
support below U suffices, and is not required to contain the full H. -/
theorem gh_sliding_tile
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (ru : M.mem R U) (all : M.MemberSubset R H) (names : GhSlideNames Z w R U H Q)
    (iw : M.mem i w) (jw : M.mem j w) :
    ∃ E, M.mem E U ∧ ∀ c, M.mem c E ↔ M.mem c R ∧ GhSlideTile w R f g z H Q i j c := by
  obtain ⟨F,fu,ig⟩ := names.1.2.2 i iw
  obtain ⟨G,gu,jg⟩ := names.1.2.2 j jw
  obtain ⟨T,tu,ff,fo⟩ := names.2.1 i F ig
  obtain ⟨B,bu,gf,go⟩ := names.2.1 j G jg
  have th : M.MemberSubset T H := by
    intro y yt
    obtain ⟨r,rr,ry⟩ := fo y yt
    exact (names.2.2 y).mpr ⟨i,iw,F,ig,r,rr,ry⟩
  have bh : M.MemberSubset B H := by
    intro y yb
    obtain ⟨r,rr,ry⟩ := go y yb
    exact (names.2.2 y).mpr ⟨j,jw,G,jg,r,rr,ry⟩
  obtain ⟨d,db,C,jc,stored⟩ := gh_support_finite Z lim up [R,T,B] (by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨ru,tu,bu,fun _ h => h.elim⟩)
  have cu := ja_mem_l S P₀ db jc.2 up.2
  have tc := ja_transitive_l S P₀ trS jc.2
  have rc := tc R (stored R (by simp))
  have lc := tc T (stored T (by simp))
  have bc := tc B (stored B (by simp))
  obtain ⟨E,eu,read⟩ := gh_sliding_block Z real idx lim trS up ru zw iw jw fu gu cu cu
  refine ⟨E,eu,?_⟩
  intro c
  rw [read]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,ar,b,br,y,_,t,_,ab,ay,bt,yt⟩
    exact ⟨F,G,ig,jg,a,ar,b,br,y,gh_sliding_partial_range Z real idx ff all th ay,
      t,gh_sliding_partial_range Z real idx gf all bh bt,ab,ay,bt,yt⟩
  · rintro ⟨F',G',if',jg',a,ar,b,br,y,_,t,_,ab,ay,bt,yt⟩
    obtain rfl := names.1.1.2 i _ _ ig if'
    obtain rfl := names.1.1.2 j _ _ jg jg'
    exact ⟨a,ar,b,br,y,gh_sliding_partial_range Z real idx ff rc lc ay,
      t,gh_sliding_partial_range Z real idx gf rc bc bt,ab,ay,bt,yt⟩

#print axioms gh_sliding_tile
end UltimateL.Intro.RankMarker
