import ColumnVpGrowingBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpStageAt / vpStageAt_m (F x a) in M :=
  ⟪∃Y,rd_entry0_sat_l(a,Y,F)∧x∈Y⟫

set_predicate VpStageLeast / vpStageLeast_m (F x a) in M :=
  ⟪VpStageAt(F,x,a)∧∀b∈a,¬VpStageAt(F,x,b)⟫

theorem vp_stage_least_exists {B P θ F D x : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (xd : M.mem x D) : ∃a,M.mem a θ∧VpStageLeast (M:=M) F x a := by
  obtain ⟨b,Y,by',xy⟩ := (read x).mp xd
  obtainₛ L,lr := ⟪a∈θ | VpStageAt(F,x,a)⟫ 
  have bl := (lr b).mpr ⟨(rec.1.2.2 b).mpr ⟨Y,by'⟩,Y,by',xy⟩
  obtain ⟨a,al,least⟩ := KP.mem_minimal_exists_d K ⟨b,bl⟩
  obtain ⟨aθ,at'⟩ := (lr a).mp al
  exact ⟨a,aθ,at',fun c ca h=>least c ((lr c).mpr ⟨rec.1.1.transitive a aθ c ca,h⟩) ca⟩

include Z in
theorem vp_stage_least_unique {θ F x a b : M.Domain}
    (oθ : M.IsOrdinal θ) (aθ : M.mem a θ) (bθ : M.mem b θ)
    (left : VpStageLeast (M:=M) F x a) (right : VpStageLeast (M:=M) F x b) : a=b := by
  rcases oθ.wellOrder.linear.compare a aθ b bθ with eq|ab|ba
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (right.2 a ab left.1).elim
  · exact (left.2 b ba right.1).elim

/-- A canonical actual ordinal clock for every member of the growing union. -/
theorem vp_stage_rank_table {B P θ F D : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y) :
    ∃J,M.IsSetFunctionFromTo I J D θ∧
      ∀x a,Rd_entry_d x a J↔M.mem x D∧M.mem a θ∧VpStageLeast (M:=M) F x a := by
  obtainₛ (point) J,jf,jr := ⟪x∈D ↦ a∈θ | VpStageLeast(F,x,a)⟫ using I
  case value =>
    intro x xd
    obtain ⟨a,aθ,least⟩ := vp_stage_least_exists Z rec read xd
    exact ⟨a,aθ,least,fun b h=>vp_stage_least_unique Z rec.1.1 aθ (by obtain ⟨Y,by',_⟩ := h.1; exact (rec.1.2.2 b).mpr ⟨Y,by'⟩) least h⟩
  exact ⟨J,jf,fun x a=>⟨fun edge=>⟨((jr x a).mp edge).1,jf.output_mem_of_pairMember edge,((jr x a).mp edge).2⟩,fun h=>(jr x a).mpr ⟨h.1,h.2.2⟩⟩⟩

/-- Any internally small subset of the union is wholly contained in
one true lower stage. This is a local regularity argument on the
literal ordinal clock, not an assumption about external countability. -/
theorem vp_growing_small_bounded {B P θ F D κ X : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ)
    (small : M.CardinalLessOrEqual I X κ) (sub : M.MemberSubset X D) :
    ∃a Y,M.mem a θ∧Rd_entry_d a Y F∧M.MemberSubset X Y := by
  obtain ⟨J,jf,jr⟩ := vp_stage_rank_table Z rec read
  obtain ⟨G,gr⟩ := ZF.exists_restriction Z I J X
  have gf := gr.isSetFunctionFromTo jf sub
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have gR : M.IsSetFunctionFromTo I G X R := ⟨gf.1,gf.2.1,fun x xx=>by
    obtain ⟨a,aθ,xa⟩ := gf.2.2 x xx
    exact ⟨a,(rr a).mpr ⟨x,xa⟩,xa⟩⟩
  have gS : M.IsSetSurjectiveOnto I G X R := fun a ar=>by
    obtain ⟨x,xa⟩ := (rr a).mp ar
    exact ⟨x,gf.input_mem_of_pairMember xa,xa⟩
  have Rθ : M.MemberSubset R θ := fun a ar=>by
    obtain ⟨x,xa⟩ := (rr a).mp ar
    exact gf.output_mem_of_pairMember xa
  have Rc := ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem κθ) small gR gS
  obtain ⟨a,aθ,bound⟩ := (ZF.small_subset_bounded_l I Z reg Rθ κθ Rc).exists_bound
  obtain ⟨Y,ay⟩ := (rec.1.2.2 a).mp aθ
  refine ⟨a,Y,aθ,ay,?_⟩
  intro x xx
  obtain ⟨b,bθ,xb⟩ := gf.2.2 x xx
  obtain ⟨Z',bz,xz⟩ := ((jr x b).mp ((gr.2 x b).mp xb).2).2.2.1
  rcases bound b ((rr b).mpr ⟨x,xb⟩) with eq|ba
  · subst b
    exact rec.1.2.1.2 a Z' Y bz ay ▸ xz
  · exact (vp_grow_chart_mono Z rec bz ay ba).2 x xz

#print axioms vp_growing_small_bounded
end UltimateL.RouteCol

