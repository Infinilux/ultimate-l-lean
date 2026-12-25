import UltimateL_WoodinIssue30FullConflict

/-!
# Issue 30: ground compatibility suffices at every new real

The only well-orders and initial maps required here are for actual
ground projections. Typed prefix closure is finite and internal.
No goodness of new projections, external well-foundedness,
countability of the model, or determinacy is assumed. DC is only
used for the ground no-stream to well-foundedness conversion.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


structure Issue30GoodTree (w S : M.Domain) : Prop where
  typed : Issue30Typed Z w S
  closed : Issue30Closed (M:=M) w S
  wf : ∀ h, Structure.IsSetFunctionFromTo I h w w → ∀ A R F,
    Issue30Chart Z S w h A R F → Wf_rel_d A R
  compare : ∀ h, Structure.IsSetFunctionFromTo I h w w → Issue30Comparable Z S w h

theorem issue30_no_ground_trail {w L S a b d X f : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (tree : Issue30GoodTree Z w S)
    (aw : M.mem a w) (path : Issue30Trail Z w S L a b d X f) : False := by
  obtain ⟨h,A,R,F,r,g,B,T,D,q,U,V,fh,left,fg,right,fu,fv,cut⟩ :=
    issue30_project_stream Z hw space tree.typed path tree.closed
  have rows i (iw : M.mem i w) : ∃ n, M.mem n w ∧ M.mem i n ∧
      Issue30Conflict (M:=M) a b h g R F T D U V n := by
    obtain ⟨j,n,t,s,u,v,_,ni,row⟩ := issue30_row_above Z hw path iw
    obtain ⟨nw,_,_,_,_,_,_,clash⟩ := issue30_row_info Z path hw row
    obtain ⟨one,two,three,four⟩ := cut _ _ _ _ _ _ row
    exact ⟨n,nw,ni,issue30_lift_clash Z left.1 right.1 one two three four clash⟩
  obtain ⟨rfl,ok,z,y,lz,ry,ne⟩ := issue30_full_conflict Z hw aw fh fg rows
  rcases tree.compare h fh A R F B T D left right with ⟨J,emb⟩|⟨J,emb⟩
  · exact ne (issue30_alignment_rigid Z left.1 right.1 (tree.wf h fh _ _ _ left)
      emb fu fv ok lz ry)
  · exact ne (issue30_alignment_rigid Z right.1 left.1 (tree.wf h fh _ _ _ right)
      emb fv fu (issue30_align_reverse ok) ry lz).symm

theorem issue30_ground_fence {w L S : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (dc : Dc_d I w) (tree : Issue30GoodTree Z w S) :
    Issue30Fence (M:=M) w S L := by
  intro a aw b _ d _
  apply issue30_blocked_of_no_stream Z dc
  intro X pool f fn step
  exact issue30_no_ground_trail Z hw space tree aw ⟨pool,fn,step⟩

/-- Even if S acquires many new branch codes in N, a common marked
position at a fixed path gives just one label. The extension need
not itself satisfy DC. -/
theorem issue30_new_labels {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w L S : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (dc : Dc_d I w) (tree : Issue30GoodTree Z w S)
    {H h : N.Domain} (path : Issue30Path ZN (k.map w) (k.map L) H h)
    (only : ∀ y, Issue30Path ZN (k.map w) (k.map L) H y → h = y) (ξ z y : N.Domain)
    (one : Issue30Label issue30MarkSchema (k.map S) H ξ z)
    (two : Issue30Label issue30MarkSchema (k.map S) H ξ y) : z = y := by
  have kw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  have ks := image_fseq_l Z ZN k.map k.inj k.full hw kw space
  exact issue30_fence_labels ZN kw ks path only
    (issue30_fence_image Z ZN k (issue30_ground_fence Z hw space dc tree)) ξ z y one two

#print axioms issue30_no_ground_trail
#print axioms issue30_ground_fence
#print axioms issue30_new_labels
end UltimateL.Intro.WeakCollapse
