import ColumnPresentedConstructibleGraph
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A finite real-quantifier receiver after universal ordinal-relation
coding. P0 arbitrary subset of κ; y literal real; a arbitrary HC/κ-small
hereditary object. A strictly larger cardinal η gives the actual small
Ready witnesses, so there is no unsupported collapse to size κ. -/
theorem vp_constructible_ordinal_seed_exact {w κ η P X D₀ E₀ B₀ L₀ C₀ F₀ D₁ E₁ B₁ L₁ C₁ F₁ D₂ E₂ B₂ L₂ C₂ F₂ i j k p y a z : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (mod₀ : VpDiagram η D₀ E₀ B₀ L₀ C₀ F₀) (mod₁ : VpDiagram η D₁ E₁ B₁ L₁ C₁ F₁)
    (mod₂ : VpDiagram η D₂ E₂ B₂ L₂ C₂ F₂)
    (ip : Rd_entry_d i p F₀) (jy : Rd_entry_d j y F₁) (ka : Rd_entry_d k a F₂)
    (empty : ∀u,¬M.mem u z)
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (ec : M.IsCardinal I η) (ke : M.mem κ η) (we : M.mem w η)
    (ps : M.MemberSubset p κ) (yf : Fn0_d w w y)
    (asize : M.CardinalLessOrEqual I C₂ κ) :
    vpConstructibleGraph.nativeTruth η X (fun t=>[i,j,k].get t) (fun t=>[D₀,E₀,D₁,E₁,D₂,E₂].get t)↔
      ∃ S,Seed (M:=M) p y S∧La_d S a := by
  rw [vp_constructible_graph_exact Z prod pow mod₀ mod₁ mod₂ ip jy ka empty]
  constructor
  · rintro ⟨B,S,small,bt,ab,sB,seed,ready⟩
    obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z bt sB ready
    exact ⟨S,seed,β,B,lev,ab⟩
  · rintro ⟨S,seed,la⟩
    have wc := ordinal_real_relative_zfc Z hw (fun b hb=>kc.1.1.mem (ps b hb)) yf seed
    obtain ⟨C,ct,sC,aC,size⟩ := vp_small_seed_and_object_support Z hw kc ps yf seed mod₂.2.2.transitive
      ((fn0_function_l K mod₂.2.2.function).output_mem_of_pairMember ka) asize
    obtain ⟨B,small,bt,ab,sB,ready⟩ :=
      (vp_small_constructible_actual_ready Z hw kc ec ke we seed.transitive wc ct sC aC size).mp la
    exact ⟨B,S,small,bt,ab,sB,seed,ready⟩
#print axioms vp_constructible_ordinal_seed_exact
end UltimateL.RouteCol
