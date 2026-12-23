import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHCountableUnion
/-! One presentation for an entire, internally countable exhaustion of
a fixed name map, not an external list of separate finite successes.
The internal incidence family is constructed by separation from the
domain exhaustion and the forward-coded graph, not from any chosen
sequence of homogeneous trees. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T F D : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

set_predicate GhNativeCutEdge / ghNativeCutEdge_m (w R f g F D i c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, rd_entry0_sat_l(i,a,D) ∧ rd_entry0_sat_l(i,b,D) ∧ GhCodePair(w,f,g,a,b,c) ∧
    ∃ z, ∃ y, rd_entry0_sat_l(a,z,F) ∧ rd_entry0_sat_l(b,y,F) ∧ z ∈ y⟫

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_native_of_internal_countable_name_exhaustion
    (tr : M.TransitiveSet T) (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)
    (both : ∀ a b, M.mem a R → M.mem b R → ∃ i, M.mem i w ∧ Rd_entry_d i a D ∧ Rd_entry_d i b D)
    (localRead : ∀ i, M.mem i w → GhPointclass Z w R θ (GhNativeCutEdge (M := M) w R f g F D i)) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨E,P,es,_,read,actual,wf⟩ := gh_forward_code Z real idx tr fn onto
  obtainₛ B,bbb := ⟪w ∪ R⟫
  obtainₛ W,_wr,wr := ⟪i,c ∈ B | i ∈ w ∧ c ∈ R ∧ GhNativeCutEdge(w,R,f,g,F,D,i,c)⟫ using J
  have words i (iw : M.mem i w) c (cr : M.mem c R) :
      Rd_entry_d i c W ↔ GhNativeCutEdge (M := M) w R f g F D i c :=
    ⟨fun x => ((wr i c).mp x).2.2.2.2,fun x => (wr i c).mpr ⟨(bbb i).mpr (.inl iw),(bbb c).mpr (.inr cr),iw,cr,x⟩⟩
  have part i (iw : M.mem i w) :
      GhPointclass Z w R θ (fun c => Rd_entry_d i c W) := gh_pc_congr Z (localRead i iw)
        fun c cf => (words i iw c ((real.2 c).mpr (fn0_function_l K cf))).symm
  have union := gh_pc_union Z real (gh_countable_union Z real ad dc th) (W := W) part
  have rf c (cr : M.mem c R) := fn0_of_function_l K ((real.2 c).mp cr)
  have all : GhPointclass Z w R θ (fun c => M.mem c E) := by
    apply gh_pc_congr Z union
    intro c cf
    have cr := (real.2 c).mpr (fn0_function_l K cf)
    constructor
    · rintro ⟨i,iw,ic⟩
      obtain ⟨a,ar,b,br,_,_,cc,z,y,az,by',mem⟩ := (words i iw c cr).mp ic
      obtain ⟨_,_,d,dd,de⟩ := (read a b).mp ((actual a b z y az by').mpr mem)
      exact gh_pair_unique Z idx (rf a ar) (rf b br) dd cc ▸ de
    · intro ce
      obtain ⟨a,b,af,bf,cc⟩ := gh_adj_unpair_real Z idx cf
      have ar := (real.2 a).mpr (fn0_function_l K af)
      have br := (real.2 b).mpr (fn0_function_l K bf)
      obtain ⟨i,iw,ia,ib⟩ := both a b ar br
      obtain ⟨z,_,az⟩ := fn.2.2 a ar
      obtain ⟨y,_,by'⟩ := fn.2.2 b br
      have mem := (actual a b z y az by').mp ((read a b).mpr ⟨ar,br,c,cc,ce⟩)
      exact ⟨i,iw,(words i iw c cr).mpr ⟨a,ar,b,br,ia,ib,cc,z,y,az,by',mem⟩⟩
  exact ⟨E,P,F,gh_presented_of_pc Z real es all,wf,read,actual,mark⟩

#print axioms gh_native_of_internal_countable_name_exhaustion
end UltimateL.Intro.RankMarker
