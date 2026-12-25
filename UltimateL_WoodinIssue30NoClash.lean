import UltimateL_WoodinIssue30NodeCuts
import UltimateL_WoodinIssue30Alignment

/-!
# Issue 30: exclude a new clash using only the ground relation

Inside the target, separate all finite simultaneous cuts of the
alleged two charts with unequal labels. The set is nonempty and
without a terminal element. No countable selection of nodes,
well-foundedness of the ambient structure, or DC in the target.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
private theorem later {w i j : M.Domain} (hw : M.IsOmega w) (hi : M.mem i w) (hj : M.mem j w) :
    ∃ k, M.mem k w ∧ M.mem i k ∧ M.mem j k := by
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi hj with eq | ij | ji
  · obtain ⟨k,su,kw⟩ := hw.1.2 j hj
    exact ⟨k,kw,eq.symm ▸ su.predecessor_mem,su.predecessor_mem⟩
  · obtain ⟨k,su,kw⟩ := hw.1.2 j hj
    exact ⟨k,kw,(su i).mpr (.inl ij),su.predecessor_mem⟩
  · obtain ⟨k,su,kw⟩ := hw.1.2 i hi
    exact ⟨k,kw,su.predecessor_mem,(su j).mpr (.inl ji)⟩

set_option maxHeartbeats 2100000 in
theorem issue30_no_digit_clash {w L S h A R F B T D ξ a b d z y i j : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (fh : Structure.IsSetFunctionFromTo I h w w)
    (block : Issue30Blocked (M:=M) w S L a b d)
    (left : Issue30Chart Z S w h A R F) (right : Issue30Chart Z S w h B T D)
    (pos : Issue30Index Z A R ξ a) (other : Issue30Index Z B T ξ b)
    (lz : Entry_d M a z F) (ry : Entry_d M b y D)
    (dw : M.mem d w) (di : Entry_d M d i z) (dj : Entry_d M d j y) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨X,E,pool,edges,wf⟩ := block
  have lf := left.1
  have rf := right.1
  obtain ⟨fl,r,_,dr,_,nodes⟩ := left
  obtain ⟨fr,q,_,dq,_,nodes'⟩ := right
  obtain ⟨U,V,fu,fv,ok⟩ := issue30_make_alignment Z fl fr pos other
  obtainₛ Y, read := ⟪x ∈ X | ∃ n ∈ w, ∃ t s u v,
    Issue30Pack(x,n,t,s,u,v) ∧ a ∈ n ∧ b ∈ n ∧ d ∈ n ∧
    Issue30Node(h,A,R,F,r,n,t) ∧ Issue30Node(h,B,T,D,q,n,s) ∧
    Formula.satisfies_isRestriction_iff(u,U,n) ∧
    Formula.satisfies_isRestriction_iff(v,V,n)⟫ using I
  have avail n (nw : M.mem n w) (an : M.mem a n) (bn : M.mem b n) (dn : M.mem d n) :
      ∃ x t s u v, M.mem x Y ∧ Issue30Pack (M:=M) x n t s u v ∧
        Issue30Node Z h A R F r n t ∧ Issue30Node Z h B T D q n s ∧
        Structure.IsRestrictionOf I u U n ∧ Structure.IsRestrictionOf I v V n := by
    obtain ⟨t,ts,lt⟩ := nodes n nw
    obtain ⟨s,ss,rs⟩ := nodes' n nw
    obtain ⟨u,un,cu,_⟩ := ds_prefix_l I Z hw fu nw
    obtain ⟨v,vn,cv,_⟩ := ds_prefix_l I Z hw fv nw
    obtain ⟨x,pack⟩ := issue30_pack Z n t s u v
    have xx := (pool x).mpr ⟨n,nw,t,ts,s,ss,u,(space u).mpr ⟨n,nw,un⟩,
        v,(space v).mpr ⟨n,nw,vn⟩,pack⟩
    exact ⟨x,t,s,u,v,(read x).mpr ⟨xx,n,nw,t,s,u,v,pack,an,bn,dn,lt,rs,cu,cv⟩,pack,lt,rs,cu,cv⟩
  obtain ⟨_,_,_,_,_,_,ff,df,_⟩ := fl
  obtain ⟨_,_,_,_,_,_,fd,dd,_⟩ := fr
  have aw := lf.1 a ((df a).mpr ⟨z,lz⟩)
  have bw := rf.1 b ((dd b).mpr ⟨y,ry⟩)
  obtain ⟨k,kw,ak,bk⟩ := later Z hw aw bw
  obtain ⟨m,mw,km,dm⟩ := later Z hw kw dw
  have tr := ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive k km
  obtain ⟨x₀,_,_,_,_,start,_⟩ := avail m mw (tr a ak) (tr b bk) dm
  have sub : M.MemberSubset Y X := fun x hx => ((read x).mp hx).1
  obtain ⟨x,hx,terminal⟩ := wf Y sub ⟨x₀,start⟩
  obtain ⟨xx,n,nw,t,s,u,v,pack,an,bn,dn,lt,rs,cu,cv⟩ := (read x).mp hx
  obtain ⟨l,su,lw⟩ := hw.1.2 n nw
  have inc : M.MemberSubset n l := fun r rn => (su r).mpr (.inl rn)
  obtain ⟨x',t',s',u',v',hx',pack',lt',rs',cu',cv'⟩ :=
    avail l lw (inc a an) (inc b bn) (inc d dn)
  have clash := issue30_clash_at_cut Z (hw.transitive (ZF.modelsKP Z) n nw)
    an bn dn lf rf fh.2.1 dr dq fu.2.1 fv.2.1 lt rs lz ry di dj ne cu cv ok
  exact terminal x' hx' (edges x xx x' (sub x' hx')
    ⟨n,t,s,u,v,l,t',s',u',v',pack,pack',su.predecessor_mem,
      issue30_cuts_extend Z inc cu cu',issue30_cuts_extend Z inc cv cv',
      issue30_nodes_extend Z inc ff lt lt',issue30_nodes_extend Z inc fd rs rs',clash⟩)


set_predicate Issue30Fence / issue30Fence_m (w S L) in M using Z :=
  ⟪∀ a ∈ w, ∀ b ∈ w, ∀ d ∈ w, Issue30Blocked(w,S,L,a,b,d)⟫

include Z in
theorem issue30_fence_image {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w S L : M.Domain} (old : Issue30Fence (M:=M) w S L) :
    Issue30Fence (M:=N) (k.map w) (k.map S) (k.map L) := by
  intro a aw b bw d dw
  obtain ⟨i,iw,rfl⟩ := (k.full w a).mp aw
  obtain ⟨j,jw,rfl⟩ := (k.full w b).mp bw
  obtain ⟨l,lw,rfl⟩ := (k.full w d).mp dw
  exact issue30_blocked_image Z ZN k (old i iw j jw l lw)

theorem issue30_fence_labels {w L S H h : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k)
    (safe : Issue30Fence (M:=M) w S L) (ξ z y : M.Domain)
    (one : Issue30Label issue30MarkSchema S H ξ z)
    (two : Issue30Label issue30MarkSchema S H ξ y) : z = y := by
  obtain ⟨A,R,F,a,left,pos,lz⟩ := (issue30_mark_denote Z hw space path only _ _ _).mp one
  obtain ⟨B,T,D,b,right,other,ry⟩ := (issue30_mark_denote Z hw space path only _ _ _).mp two
  have aw := left.1.1 a ((left.1.2.2.2.2.2.2.2.1 a).mpr ⟨z,lz⟩)
  have bw := right.1.1 b ((right.1.2.2.2.2.2.2.2.1 b).mpr ⟨y,ry⟩)
  have fz := left.1.2.2.2.2.2.2.2.2 a z lz
  have fy := right.1.2.2.2.2.2.2.2.2 b y ry
  have digits d (dw : M.mem d w) i j (di : Entry_d M d i z) (dj : Entry_d M d j y) :=
    issue30_no_digit_clash Z hw space path.1 (safe a aw b bw d dw)
      left right pos other lz ry dw di dj
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fz.1.1 fy.1.1
  intro d i
  constructor
  · intro di
    have dw := fz.input_mem_of_pairMember di
    obtain ⟨j,_,dj⟩ := fy.2.2 d dw
    exact (digits d dw i j di dj).symm ▸ dj
  · intro di
    have dw := fy.input_mem_of_pairMember di
    obtain ⟨j,_,dj⟩ := fz.2.2 d dw
    exact digits d dw j i dj di ▸ dj

theorem issue30_fence_position (τ : UnarySchema 3) {w L S H h R D : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k) (sub : M.MemberSubset D R)
    (total : ∀ y, M.mem y R → ∃ e, M.mem e w ∧ Issue30Addr (issue30AddressSchema τ) H e y)
    (safe : Issue30Fence (M:=M) w S L) (hit : Issue30ChartHit Z τ w L S h R D) :
    ∃ ξ, M.IsOrdinal ξ ∧
      Issue30Position issue30MarkSchema (issue30AddressSchema τ) S H R ξ D := by
  obtain ⟨A,T,F,m,ξ,z,chart,index,label,bits⟩ := hit
  refine ⟨ξ,index.1,(issue30Position_iff_mark _ _ Z.1 hw sub total
    (issue30_fence_labels Z hw space path only safe ξ)).mpr ⟨z,?_,?_⟩⟩
  · exact (issue30_mark_denote Z hw space path only _ _ _).mpr ⟨A,T,F,m,chart,index,label⟩
  · intro e ew y yr read
    exact bits e ew y yr ((issue30_address_denote Z τ hw space path only _ _).mp read)

#print axioms issue30_no_digit_clash
#print axioms issue30_fence_image
#print axioms issue30_fence_labels
#print axioms issue30_fence_position
end UltimateL.Intro.WeakCollapse
