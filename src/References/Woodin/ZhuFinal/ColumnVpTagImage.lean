import ColumnVpDigitTag
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
local_alias "JN" => kp_pair_l KN

theorem plain_clock_pull (e : FullMap N M) {w L H : N.Domain}
    (clock : PlainClock Z (e.map w) (e.map L) (e.map H)) : PlainClock W w L H := by
  have ent (x y f : N.Domain) : Rd_entry_d x y f ↔ Rd_entry_d (e.map x) (e.map y) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1 x y f
  refine ⟨?_,?_,?_,?_⟩
  · have fn := (rq_fn_image_l W Z e.map e.inj e.full w w L).mpr (fn0_of_function_l K clock.left.1)
    exact ⟨fn0_function_l KN fn,fun x y a xa ya=>e.inj (clock.left.2 _ _ _ ((ent x a L).mp xa) ((ent y a L).mp ya))⟩
  · have fn := (rq_fn_image_l W Z e.map e.inj e.full w w H).mpr (fn0_of_function_l K clock.right.1)
    exact ⟨fn0_function_l KN fn,fun x y a xa ya=>e.inj (clock.right.2 _ _ _ ((ent x a H).mp xa) ((ent y a H).mp ya))⟩
  · intro i j n il jh
    exact clock.disjoint _ _ _ ((ent i n L).mp il) ((ent j n H).mp jh)
  · intro n nw
    obtain ⟨i,iw,ih⟩ := clock.cover (e.map n) (e.mem.mpr nw)
    obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
    exact ⟨i',iw',ih.elim (fun h=>.inl ((ent i' n L).mpr h)) (fun h=>.inr ((ent i' n H).mpr h))⟩

include Z W in
theorem digit_tag_image (e : FullMap N M) {w L H o r x n v : N.Domain} :
    VpDigitTag (M:=N) w L H o r x n v ↔ VpDigitTag (M:=M) (e.map w) (e.map L) (e.map H) (e.map o) (e.map r) (e.map x) (e.map n) (e.map v) := by
  let ρ : Env N 8 := ⟨fun i=>[w,L,H,o,r,x,n,v].get i,fun _=>w⟩
  exact (vpDigitTag_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l e.map e.inj e.full (vpDigitTag_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)) ρ).trans
      (vpDigitTag_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)))

set_predicate VpTagGraph / vpTagGraph_m (w R L H o F a) in M :=
  ⟪∀ r,r∈a ↔ r∈R ∧ ∃x∈R,∃n∈w,∃v∈w,∃y∈R,rd_entry0_sat_l(x,y,F) ∧ rd_entry0_sat_l(n,v,y) ∧
      VpDigitTag(w,L,H,o,r,x,n,v)⟫

include Z in
theorem tag_graph_exists (w R L H o F : M.Domain) : ∃a,VpTagGraph (M:=M) w R L H o F a := by
  obtainₛ a,ar := ⟪r∈R | ∃x∈R,∃n∈w,∃v∈w,∃y∈R,rd_entry0_sat_l(x,y,F) ∧ rd_entry0_sat_l(n,v,y)∧VpDigitTag(w,L,H,o,r,x,n,v)⟫
  exact ⟨a,ar⟩

#print axioms plain_clock_pull
#print axioms digit_tag_image
#print axioms tag_graph_exists
end UltimateL.RouteCol
