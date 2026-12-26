import ColumnVpClosingCut
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Cofinally many true lower cuts are internally elementary in any
fixed actual binary relation structure on the growing union. -/
theorem vp_growing_elementary_cut {B P θ F D w κ c R a : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ) (wθ : M.mem w θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (stages : ∀a X,Rd_entry_d a X F→M.CardinalLessOrEqual I X κ)
    (coded : Smdl_d I c D R) (aθ : M.mem a θ) :
    ∃γ X d S,M.mem γ θ∧M.IsOrdinal γ∧M.mem a γ∧
      M.TransitiveSet X∧Ssub_d I c d D R X S∧Selem_d I w c d∧
      (∀x,M.mem x X↔∃b Y,M.mem b γ∧Rd_entry_d b Y F∧M.mem x Y) := by
  obtain ⟨u,V,T,L,Q,K',sk⟩ := ssk_exists_l I C hw c coded.2.1
  obtain ⟨J,jj⟩ := ZF.exists_identityBijection Z I w
  obtain ⟨t,tt⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw sk.codes) ⟨J,jj.1⟩ sk.labels
  obtain ⟨j,hj⟩ := inf.2
  have lc := ZF.exists_compositionInjection Z I tt hj
  obtain ⟨γ,X,gθ,go,ag,xt,xd,cl,readX⟩ := vp_growing_closed_cut Z rec read reg κθ wθ limit hw inf stages sk.params sk.domain sk.graph lc aθ
  obtain ⟨d,S,sub,elem⟩ := selem_of_skolem_l I Z hw coded sk.codes xd
    (sk.point_mem_l I Z hw coded cl) (sk.closed_l I xd cl)
  exact ⟨γ,X,d,S,gθ,go,ag,xt,sub,elem,readX⟩

set_predicate VpLoopRel / vpLoopRel_m (G x y) in M :=
  ⟪x∈y∨(x=y∧x∈G)⟫

/-- A unary predicate can be stored as self-loops in the actual binary
membership structure. True membership and the predicate can both be
read in every transitive cut. -/
theorem vp_loop_structure {D G : M.Domain} (ne : ∃x,M.mem x D) :
    ∃c R,Smdl_d I c D R∧
      ∀x y,M.mem x D→M.mem y D→
        (Rd_entry_d x y R↔M.mem x y∨(x=y∧M.mem x G)) := by
  let ρ : Env M 1 := ⟨fun _=>G,fun _=>G⟩
  let φ : BinarySchema 1 := ⟨closedₛ vpLoopRel_m (.bound 2) (.bound 1) .newest⟩
  obtain ⟨c,R,sm,rr⟩ := smdl_exists_l I Z φ ρ ne
  have sat x y : φ.denote ρ x y↔M.mem x y∨(x=y∧M.mem x G) := by
    simp only [φ,ρ,schema_eval,vpLoopRel_sat_l]
    exact or_congr Iff.rfl (and_congr ⟨fun h=>Z.1.eq_of_same_members _ _ h,fun h=>h ▸ fun _=>Iff.rfl⟩ Iff.rfl)
  exact ⟨c,R,sm,fun x y xd yd=>(rr x y).trans ⟨fun h=>(sat x y).mp h.2.2,fun h=>⟨xd,yd,(sat x y).mpr h⟩⟩⟩

theorem vp_loop_cut_read {D G c R X d S : M.Domain}
    (read : ∀x y,M.mem x D→M.mem y D→
       (Rd_entry_d x y R↔M.mem x y∨(x=y∧M.mem x G)))
    (sub : Ssub_d I c d D R X S) :
    (∀x y,M.mem x X→M.mem y X→(M.mem x y↔Rd_entry_d x y S∧x≠y))∧
    (∀x,M.mem x X→(M.mem x G↔Rd_entry_d x x S)) := by
  have localread x y (xx : M.mem x X) (yx : M.mem y X) :
      Rd_entry_d x y S↔M.mem x y∨(x=y∧M.mem x G) :=
    (sub.relation x y).trans ⟨fun h=>(read x y (sub.subset x xx) (sub.subset y yx)).mp h.2.2,
      fun h=>⟨xx,yx,(read x y (sub.subset x xx) (sub.subset y yx)).mpr h⟩⟩
  refine ⟨?_,?_⟩
  · intro x y xx yx
    refine ⟨fun h=>⟨(localread x y xx yx).mpr (.inl h),fun eq=>(KP.mem_irrefl_d K y (eq ▸ h))⟩,
      fun h=>((localread x y xx yx).mp h.1).elim id (fun eq=>(h.2 eq.1).elim)⟩
  · intro x xx
    exact ⟨fun xg=>(localread x x xx xx).mpr (.inr ⟨rfl,xg⟩),
      fun edge=>((localread x x xx xx).mp edge).elim (fun h=>(KP.mem_irrefl_d K x h).elim) And.right⟩

#print axioms vp_growing_elementary_cut
#print axioms vp_loop_cut_read
end UltimateL.RouteCol

