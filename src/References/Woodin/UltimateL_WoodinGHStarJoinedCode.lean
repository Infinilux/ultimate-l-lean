import UltimateL_WoodinGHMixedStageEdges
import UltimateL_WoodinGHCountableUnion
import UltimateL_WoodinGHOmegaNameRouteDef
/-! Build one homogeneous edge diagram from the actual mixed stage edges.
The two closure uses act on definable incidence tables in the model.
Nowhere is a sequence of homogeneous representations selected. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e V L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

set_predicate GhJoinedTaggedBlock / ghJoinedTaggedBlock_m (w R f g e L i j c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧ ∃ p ∈ R, ∃ q ∈ R,
      GhOmegaRoute(w,R,f,g,e,i,a,p) ∧ GhOmegaRoute(w,R,f,g,e,j,b,q) ∧
      ∃ F G, rd_entry0_sat_l(i,F,L) ∧ rd_entry0_sat_l(j,G,L) ∧ GhMixedEdge(F,G,p,q)⟫

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_joined_block_pc (seqF : M.IsSetFunctionFromTo J L w V) {i j : M.Domain} (iw : M.mem i w) (jw : M.mem j w)
    (routes : ∀ k, M.mem k w → GhBinaryTest Z w R θ (GhOmegaRoute (M:=M) w R f g e k))
    (edges : ∀ F G, Rd_entry_d i F L → Rd_entry_d j G L → GhBinaryTest Z w R θ (GhMixedEdge (M:=M) F G)) :
    GhPointclass Z w R θ (GhJoinedTaggedBlock (M:=M) w R f g e L i j) := by
  obtain ⟨F,_,if'⟩ := seqF.2.2 i iw
  obtain ⟨G,_,jg⟩ := seqF.2.2 j jw
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  let t a b p q := GhOmegaRoute (M:=M) w R f g e i a p ∧ GhOmegaRoute (M:=M) w R f g e j b q ∧ GhMixedEdge (M:=M) F G p q
  let block a b := ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ t a b p q
  have pr : GhBinaryTest Z w R θ block := by
    intro A B na nb
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ t (A x) (B x) p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => t (A (l x)) (B (l x)) (r x) q) ?_
    have aa := gh_real_comp Z real co.2.1 co.1
    have ll := gh_real_comp Z real co.1 co.1
    exact gh_pc_and Z real ad dc th (routes i iw (gh_real_comp Z real na ll) aa)
      (gh_pc_and Z real ad dc th (routes j jw (gh_real_comp Z real nb ll) co.2.1) (edges F G if' jg aa co.2.1))
  obtain ⟨X,xp,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) (Q:=block) @pr f g
  refine ⟨X,xp,fun c cf => (hit c cf).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ar,b,br,cc,p,pr,q,qr,ap,bq,v⟩
    exact ⟨a,ar,b,br,cc,p,pr,q,qr,ap,bq,F,G,if',jg,v⟩
  · rintro ⟨a,ar,b,br,cc,p,pr,q,qr,ap,bq,F',G',ef,eg,v⟩
    obtain rfl := seqF.1.2 i F F' if' ef
    obtain rfl := seqF.1.2 j G G' jg eg
    exact ⟨a,ar,b,br,cc,p,pr,q,qr,ap,bq,v⟩

include real ad dc th in
set_option maxHeartbeats 1700000 in
theorem gh_actual_joined_omega_edge_code (seqF : M.IsSetFunctionFromTo J L w V)
    (routes : ∀ k, M.mem k w → GhBinaryTest Z w R θ (GhOmegaRoute (M:=M) w R f g e k))
    (edges : ∀ i j, M.mem i w → M.mem j w → ∀ F G, Rd_entry_d i F L → Rd_entry_d j G L →
         GhBinaryTest Z w R θ (GhMixedEdge (M:=M) F G)) :
    ∃ E, GhPresented Z w R θ E ∧ ∀ c, M.mem c E ↔ M.mem c R ∧
      ∃ i, M.mem i w ∧ ∃ j, M.mem j w ∧ GhJoinedTaggedBlock (M:=M) w R f g e L i j c := by
  have count := gh_countable_union Z real ad dc th
  obtainₛ D,dd := ⟪w ∪ R⟫
  have rmem x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  have row i (iw : M.mem i w) : GhPointclass Z w R θ (fun c => ∃ j, M.mem j w ∧ GhJoinedTaggedBlock (M:=M) w R f g e L i j c) := by
    obtainₛ W,_wr,wr := ⟪j,c ∈ D | j ∈ w ∧ c ∈ R ∧ GhJoinedTaggedBlock(w,R,f,g,e,L,i,j,c)⟫ using J
    have law j (jw : M.mem j w) c (cr : M.mem c R) :
        Rd_entry_d j c W ↔ GhJoinedTaggedBlock (M:=M) w R f g e L i j c :=
      ⟨fun r => ((wr j c).mp r).2.2.2.2,fun r => (wr j c).mpr ⟨(dd j).mpr (.inl jw),(dd c).mpr (.inr cr),jw,cr,r⟩⟩
    have each j (jw : M.mem j w) : GhPointclass Z w R θ (fun c => Rd_entry_d j c W) :=
      gh_pc_congr Z (gh_joined_block_pc Z real ad dc th seqF iw jw routes (edges i j iw jw))
        fun c cf => (law j jw c (rmem c cf)).symm
    apply gh_pc_congr Z (gh_pc_union Z real count each)
    exact fun c cf => exists_congr fun j => and_congr_right fun jw => law j jw c (rmem c cf)
  obtainₛ W,_wr,wr := ⟪i,c ∈ D | i ∈ w ∧ c ∈ R ∧ ∃ j ∈ w, GhJoinedTaggedBlock(w,R,f,g,e,L,i,j,c)⟫ using J
  have law i (iw : M.mem i w) c (cr : M.mem c R) : Rd_entry_d i c W ↔
       ∃ j, M.mem j w ∧ GhJoinedTaggedBlock (M:=M) w R f g e L i j c :=
    ⟨fun r => ((wr i c).mp r).2.2.2.2,fun r => (wr i c).mpr ⟨(dd i).mpr (.inl iw),(dd c).mpr (.inr cr),iw,cr,r⟩⟩
  have each i (iw : M.mem i w) : GhPointclass Z w R θ (fun c => Rd_entry_d i c W) :=
     gh_pc_congr Z (row i iw) fun c cf => (law i iw c (rmem c cf)).symm
  obtain ⟨E,ee⟩ := gh_index_union Z R W w
  have pres := count W (fun i iw _ cell => gh_index_member Z real cell (each i iw)) E ee
  refine ⟨E,pres,fun c => (ee c).trans (and_congr_right fun cr => exists_congr fun i =>
    and_congr_right fun iw => law i iw c cr)⟩
#print axioms gh_actual_joined_omega_edge_code
end UltimateL.Intro.RankMarker
