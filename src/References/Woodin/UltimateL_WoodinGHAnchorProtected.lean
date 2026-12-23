import UltimateL_WoodinGHAnchorBase
import UltimateL_WoodinGHRowHC
/-! A single fixed protected graph on two tagged sets of names covers *all*
reals in every ambient graph extending it without adding predecessors of
those names. The rest of the ambient graph can be arbitrary; it need not
already carry a collapse or a countable chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 950000 in
theorem gh_protected_real_base {w R f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) :
    ∃ L P T F, (∀ b, M.mem b L ↔ M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b) ∧
      M.MemberSubset R T ∧ Wc_map_d L P T F ∧
      (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y)) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x F) := by
  obtain ⟨T,G,tr,all,fn,onto,anchors⟩ := gh_anchor_base_map Z real idx
  obtainₛ L,lr := ⟪b ∈ R | GhAnchorBaseLabel(w,R,f,g,b)⟫
  obtainₛ (point) F,ff,read := ⟪b ∈ L ↦ x ∈ T | rd_entry0_sat_l(b,x,G)⟫ using J
  case value =>
    intro b bl
    obtain ⟨x,xt,bx⟩ := fn.2.2 b ((lr b).mp bl).1
    exact ⟨x,xt,bx,fun y h => fn.1.2 b x y bx h⟩
  have sur : M.IsSetSurjectiveOnto J F L T := by
    intro x xt
    obtain ⟨b,br,yes,bx⟩ := onto x xt
    have bl := (lr b).mpr ⟨br,yes⟩
    exact ⟨b,bl,(read b x).mpr ⟨bl,bx⟩⟩
  obtainₛ P,_rel,arcs := ⟪a,b ∈ L | ∃ x ∈ T, ∃ y ∈ T,
    rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(b,y,F) ∧ x ∈ y⟫ using J
  have edge (a b x y) (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F) :
      Rd_entry_d a b P ↔ M.mem x y := by
    refine ⟨?_,fun xy => (arcs a b).mpr ⟨ff.input_mem_of_pairMember ax,ff.input_mem_of_pairMember by',
      x,ff.output_mem_of_pairMember ax,y,ff.output_mem_of_pairMember by',ax,by',xy⟩⟩
    rintro ab
    obtain ⟨_,_,x',_,y',_,ax',by'',xy⟩ := (arcs a b).mp ab
    exact (ff.1.2 a x' x ax' ax) ▸ (ff.1.2 b y' y by'' by') ▸ xy
  refine ⟨L,P,T,F,lr,all,⟨tr,fn0_of_function_l K ff,sur,?_⟩,edge,?_⟩
  · intro a _ x _ ax y yt
    constructor
    · intro yx
      obtain ⟨b,bl,by'⟩ := sur y yt
      exact ⟨b,bl,(edge b a y x by' ax).mpr yx,by'⟩
    · rintro ⟨b,_,ba,by'⟩
      exact (edge b a y x by' ax).mp ba
  · intro x b xr xb
    exact (read b x).mpr ⟨(lr b).mpr ⟨(real.2 b).mpr (fn0_function_l K xb.1),.inl ⟨x,xr,xb⟩⟩,
      anchors x b xr xb⟩

/-- Put an existing counted chart on a proper name set inside an
arbitrary full real-name graph. No restriction on *outgoing* arcs of
the protected names is needed. -/
theorem gh_protected_counted_chart {w R L P Q T H C : M.Domain}
    (lr : M.MemberSubset L R) (chart : GhCountedChart Z w L P T H C)
    (same : ∀ a b, M.mem a L → M.mem b L → (Rd_entry_d a b P ↔ Rd_entry_d a b Q))
    (closed : ∀ a b, M.mem a R → M.mem b L → Rd_entry_d a b Q → M.mem a L) :
    GhCountedChart Z w R Q T H C := by
  have cl {j a} (ja : Rd_entry_d j a C) := chart.names.output_mem_of_pairMember ja
  refine ⟨chart.ground,chart.onto,chart.names.mono_target_l J lr,?_,?_⟩
  · intro i j a b s t is jt ia jb
    exact (same a b (cl ia) (cl jb)).symm.trans (chart.atoms i j a b s t is jt ia jb)
  intro i a b ia br ba
  have bl := closed b a br (cl ia) ba
  obtain ⟨j,c,jc,pred⟩ := chart.exhaust i a b ia bl ((same b a bl (cl ia)).mpr ba)
  refine ⟨j,c,jc,?_⟩
  intro t tr
  by_cases tl : M.mem t L
  · exact (same t c tl (cl jc)).symm.trans ((pred t tl).trans (same t b tl bl))
  exact iff_of_false (fun tc => tl (closed t c tr (cl jc) tc)) (fun tb => tl (closed t b tr bl tb))

/-- Uniform in every extension of the same protected base. The map and
carrier used below are only for the base, not for the extension Q. -/
theorem gh_cover_of_protected_base {w R L P T F Q : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (lr : M.MemberSubset L R)
    (all : M.MemberSubset R T) (wf : Wc_map_d L P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (same : ∀ a b, M.mem a L → M.mem b L → (Rd_entry_d a b P ↔ Rd_entry_d a b Q))
    (closed : ∀ a b, M.mem a R → M.mem b L → Rd_entry_d a b Q → M.mem a L)
    {x} (xr : M.mem x R) : ∃ a, M.mem a L ∧ GhRealRow Z w R Q a x := by
  obtain ⟨a,al,_⟩ := wf.onto x (all x xr)
  have choice := gh_choice_of_dc Z real.1 ⟨a,al⟩ dc
  obtain ⟨B,H,tc,fn,sur,hc⟩ := gh_real_tc_enumeration Z real xr
  obtain ⟨i,iw,ix⟩ := sur x tc.2.1
  obtain ⟨C,chart,_⟩ := gh_counted_chart_in_source Z choice tc.1
    (tc.2.2 T wf.transitive (all x xr)) fn sur wf edge
  obtain ⟨b,bl,ib⟩ := chart.names.2.2 i iw
  exact ⟨b,bl,B,H,C,i,tc.1,hc,gh_protected_counted_chart Z lr chart same closed,ix,ib⟩

#print axioms gh_protected_real_base
#print axioms gh_protected_counted_chart
#print axioms gh_cover_of_protected_base
end UltimateL.Intro.RankMarker
