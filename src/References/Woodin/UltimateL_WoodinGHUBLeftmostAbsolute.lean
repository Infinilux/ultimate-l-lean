import UltimateL_WoodinHCChartLeastStep
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! Steel DMT Theorem 4.3: the fixed-tree leftmost branch is absolute on
old real inputs. One tests the old finite prefix of any purported better
outer branch using a genuine ground subtree and the old-real projection
reflection theorem. No assumption of no new reals or branches is made. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K'" => ZF.modelsKP W
local_alias "J'" => kp_pair_l K'

include Z in
private theorem ub_prefix_compare {ω Q i j a b p : M.Domain}
    (hw : M.IsOmega ω) (iw : M.mem i ω) (jw : M.mem j ω)
    (af : M.IsSetFunctionFromTo J a i Q) (bf : M.IsSetFunctionFromTo J b j Q)
    (pf : M.IsSetFunction J p) (ap : M.MemberSubset a p) (bp : M.MemberSubset b p) :
    M.MemberSubset a b ∨ M.MemberSubset b a := by
  have ac := (ds_restrict_iff_l J af pf).mpr ap
  have bc := (ds_restrict_iff_l J bf pf).mpr bp
  rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|lt|gt
  · exact .inl (ds_prefix_mono_l J af bf.1 ac bc (eq ▸ fun _ => id))
  · exact .inl (ds_prefix_mono_l J af bf.1 ac bc (((hw.isOrdinal K).mem jw).transitive.memberSubset lt))
  · exact .inr (ds_prefix_mono_l J bf af.1 bc ac (((hw.isOrdinal K).mem iw).transitive.memberSubset gt))

variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

include Z W ei ef in
set_option maxHeartbeats 2300000 in
theorem gh_ub_anchored_branch_reflect {ω κ Q F T c r : M.Domain} {p : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (dc : Dc_d J ω)
    (pair : M.IsCartesianProduct J Q ω κ) (space : Fseq_space_d J ω Q F) (tree : Tree_d F T)
    (cf : M.IsSetFunctionFromTo J c ω ω) (rF : M.mem r F)
    (path : GhChartBranch W (e ω) (e Q) (e F) (e T) (e c) p)
    (rp : N.MemberSubset (e r) p) :
    ∃ b, GhChartBranch Z ω Q F T c b ∧ M.MemberSubset r b := by
  obtain ⟨n,nw,rf⟩ := (space r).mp rF
  obtainₛ U,cut := ⟪s ∈ T | s ⊆ r ∨ r ⊆ s⟫
  have treeU : Tree_d F U := by
    refine ⟨fun s su => tree.1 s ((cut s).mp su).1,?_⟩
    intro s su t tf ts
    obtain ⟨st,alt⟩ := (cut s).mp su
    refine (cut t).mpr ⟨tree.2 s st t tf ts,?_⟩
    rcases alt with sr|rs
    · exact .inl (fun a at' => sr a (ts a at'))
    · obtain ⟨_,_,sf⟩ := (space s).mp (tree.1 s st)
      obtain ⟨j,jw,tf⟩ := (space t).mp tf
      exact ub_prefix_compare Z hw jw nw tf rf sf.1 ts rs
  have rp' := image_function_l (hEN:=W.1) (hPN:=KP.exists_pair K') e ei ef rf
  have sf' := image_fseq_l Z W e ei ef hw hw' space
  have hit : Tp_projection_d J' (e ω) (e ω) (e Q) (e F) (e U) (e c) := by
    refine ⟨p,path.1,?_,path.2.2⟩
    intro s sf sp
    have st := path.2.1 s sf sp
    obtain ⟨a,at',rfl⟩ := (ef T s).mp st
    obtain ⟨i,iw,af⟩ := (sf' (e a)).mp sf
    have order := ub_prefix_compare W hw' iw ((image_member_l e ei ef).mpr nw) af rp' path.1.1 sp rp
    exact (image_member_l e ei ef).mpr ((cut a).mpr ⟨at',order.imp
      (image_subset_iff_l e ei ef).mp (image_subset_iff_l e ei ef).mp⟩)
  obtain ⟨b,bf,bu,bl⟩ := tp_projection_reflect_l Z W e ei ef hw hw' dc pair space treeU cf hit
  obtain ⟨s,sf,sb,_⟩ := ds_prefix_l J Z hw bf nw
  have sp := (ds_restrict_iff_l J sf bf.1).mp sb
  have su := bu s ((space s).mpr ⟨n,nw,sf⟩) sp
  obtain ⟨_,alt⟩ := (cut s).mp su
  have rb : M.MemberSubset r b := by
    rcases alt with sr|rs
    · have rs := (ds_restrict_iff_l J sf rf.1).mpr sr
      intro d dr
      obtain ⟨i,a,ia⟩ := rf.1.1 d dr
      have ir : Rd_entry_d i a r := ⟨d,ia,dr⟩
      obtain ⟨x,xa,xs⟩ := (rs.2 i a).mpr ⟨rf.input_mem_of_pairMember ir,ir⟩
      exact kpair_unique_l M Z.1 xa ia ▸ sp x xs
    · exact fun a ar => sp a (rs a ar)
  exact ⟨b,⟨bf,fun s sf sb => ((cut s).mp (bu s sf sb)).1,bl⟩,rb⟩

include Z W ei ef in
set_option maxHeartbeats 2800000 in
theorem gh_ub_leftmost_branch_image {ω κ Q F T c b : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (dc : Dc_d J ω)
    (pair : M.IsCartesianProduct J Q ω κ) (space : Fseq_space_d J ω Q F) (tree : Tree_d F T)
    (chosen : GhChartLeftmost Z ω Q F T c b) :
    GhChartLeftmost W (e ω) (e Q) (e F) (e T) (e c) (e b) := by
  have cf := chosen.1.2.2.1
  have old := chosen.1
  have bf := image_function_l (hEN:=W.1) (hPN:=KP.exists_pair K') e ei ef old.1
  have pr : GhChartBranch W (e ω) (e Q) (e F) (e T) (e c) (e b) := by
    refine ⟨bf,fun s hs sub => by
      obtain ⟨a,af,rfl⟩ := (ef F s).mp hs
      exact (image_member_l e ei ef).mpr (old.2.1 a af ((image_subset_iff_l e ei ef).mp sub)),
      ?_⟩
    obtain ⟨d,df⟩ := tp_left_l J Z pair
    exact ((df.image_l Z W e ei ef).projection_l J' W bf).mp
      (image_fseq_recode_l Z W e ei ef df.1 old.1 ((df.projection_l J Z old.1).mpr old.2.2))
  refine ⟨pr,?_⟩
  intro i iw a u α iu ua p path same v β iv vb bad
  obtain ⟨n,nw,rfl⟩ := (ef ω i).mp iw
  have image {s i a} (sr : M.IsSetRelation J s) :
      N.PairMember J' (e i) (e a) (e s) ↔ M.PairMember J i a s := by
    constructor
    · intro h
      obtain ⟨i',a',edge,ri,ra⟩ := (image_entries_l e ef sr (e i) (e a)).mp h
      exact ei ri ▸ ei ra ▸ edge
    · intro h
      exact (image_entries_l e ef sr _ _).mpr ⟨i,a,h,rfl,rfl⟩
  obtain ⟨u₀,uQ,nu⟩ := old.1.2.2 n nw
  have nu' := (image old.1.1.1).mpr nu
  obtain rfl : u = e u₀ := bf.1.2 _ _ _ iu nu'
  obtain ⟨a₀,_,α₀,_,uPair⟩ := (pair u₀).mp uQ
  obtain ⟨rfl,rfl⟩ := J'.injective ua (image_kpair_l e ef uPair)
  obtain ⟨v₀,vQ,rfl⟩ := (ef Q v).mp (path.1.output_mem_of_pairMember iv)
  obtain ⟨a₁,_,β₀,_,vPair⟩ := (pair v₀).mp vQ
  obtain ⟨av,rfl⟩ := J'.injective vb (image_kpair_l e ef vPair)
  obtain rfl : a₀=a₁ := ei av
  obtain ⟨m,nm,mw⟩ := hw.1.2 n nw
  have mw' := (image_member_l e ei ef).mpr mw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J' W hw' path.1 mw'
  have sp := (ds_restrict_iff_l J' sf path.1.1).mp sc
  have space' := image_fseq_l Z W e ei ef hw hw' space
  obtain ⟨r,rF,rfl⟩ := (ef F s).mp ((space' s).mpr ⟨e m,mw',sf⟩)
  obtain ⟨_,_,rf⟩ := (space r).mp rF
  obtain ⟨q,qp,rq⟩ := gh_ub_anchored_branch_reflect Z W e ei ef hw hw' dc pair space tree cf rF path sp
  have read {j d} (jm : M.mem j m) (edge : N.PairMember J' (e j) (e d) p) :
      Rd_entry_d j d q := by
    have jr := (image rf.1.1).mp ((sc.2 _ _).mpr ⟨(image_member_l e ei ef).mpr jm,edge⟩)
    obtain ⟨z,zd,zr⟩ := jr
    exact ⟨z,zd,rq z zr⟩
  have near j jn d (jd : Rd_entry_d j d b) := read ((nm j).mpr (.inl jn))
    (same (e j) ((image_member_l e ei ef).mpr jn) (e d) ((image old.1.1.1).mpr jd))
  exact chosen.2 n nw _ _ _ nu uPair q qp near _ _ (read nm.predecessor_mem iv) vPair
    ((image_member_l e ei ef).mp bad)


/-- The exact comparison parameter of tree production, written in the
object language so it can be tested in a small forcing extension. -/
set_predicate GhUBLeftDigit / ghUBLeftDigit_m (w Q F T x i a) in M using Z, Z.1, J :=
  ⟪∃ b u v, ghChartLeftmost_sat_l(w,Q,F,T,x,b) ∧
    rd_entry0_sat_l(i,u,b) ∧ kpair0_sat_l(u,v,a)⟫

set_predicate GhUBLeftLE / ghUBLeftLE_m (w Q F T x y i) in M using Z, Z.1, J :=
  ⟪∃ a b, GhUBLeftDigit(w,Q,F,T,x,i,a) ∧ GhUBLeftDigit(w,Q,F,T,y,i,b) ∧ (a=b ∨ a∈b)⟫

include Z W ei ef in
set_option maxHeartbeats 2200000 in
theorem gh_ub_left_digit_image {ω κ Q F T x i : M.Domain} {a : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (dc : Dc_d J ω)
    (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q ω κ)
    (space : Fseq_space_d J ω Q F) (tree : Tree_d F T)
    (xf : M.IsSetFunctionFromTo J x ω ω) (iw : M.mem i ω) :
    GhUBLeftDigit W (e ω) (e Q) (e F) (e T) (e x) (e i) a ↔
      ∃ b, GhUBLeftDigit Z ω Q F T x i b ∧ a=e b := by
  constructor
  · rintro ⟨p,u,v,lp,iu,uv⟩
    obtain ⟨q,ql⟩ := gh_chart_leftmost_exists Z hw oκ pair space
      (tp_projection_reflect_l Z W e ei ef hw hw' dc pair space tree xf ⟨p,lp.1⟩)
    have oq := image_ordinal_l e ei ef Z.1 (fun _ => KP.mem_minimal_exists_d K') oκ
    have pq := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair K') e ei ef pair
    obtain rfl := gh_chart_leftmost_unique W hw' oq pq lp
      (gh_ub_leftmost_branch_image Z W e ei ef hw hw' dc pair space tree ql)
    obtain ⟨u',uQ,iu'⟩ := ql.1.1.2.2 i iw
    have eu := lp.1.1.1.2 _ _ _ iu
      ((image_entries_l e ef ql.1.1.1.1 _ _).mpr ⟨i,u',iu',rfl,rfl⟩)
    subst u
    obtain ⟨v',_,b,_,code⟩ := (pair u').mp uQ
    exact ⟨b,⟨q,u',v',ql,iu',code⟩,(J'.injective uv (image_kpair_l e ef code)).2⟩
  · rintro ⟨a,⟨b,u,v,bl,iu,uv⟩,rfl⟩
    exact ⟨e b,e u,e v,gh_ub_leftmost_branch_image Z W e ei ef hw hw' dc pair space tree bl,
      (image_entries_l e ef bl.1.1.1.1 _ _).mpr ⟨i,u,iu,rfl,rfl⟩,image_kpair_l e ef uv⟩

include Z W ei ef in
theorem gh_ub_left_comparison_absolute {ω κ Q F T x y i : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (dc : Dc_d J ω)
    (oκ : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q ω κ)
    (space : Fseq_space_d J ω Q F) (tree : Tree_d F T)
    (xf : M.IsSetFunctionFromTo J x ω ω) (yf : M.IsSetFunctionFromTo J y ω ω)
    (iw : M.mem i ω) :
    GhUBLeftLE Z ω Q F T x y i ↔ GhUBLeftLE W (e ω) (e Q) (e F) (e T) (e x) (e y) (e i) := by
  constructor
  · rintro ⟨a,b,xa,yb,cmp⟩
    refine ⟨e a,e b,(gh_ub_left_digit_image Z W e ei ef hw hw' dc oκ pair space tree xf iw).mpr ⟨a,xa,rfl⟩,
      (gh_ub_left_digit_image Z W e ei ef hw hw' dc oκ pair space tree yf iw).mpr ⟨b,yb,rfl⟩,?_⟩
    exact cmp.imp (fun eq d => (Z.1.eq_of_same_members a b eq) ▸ Iff.rfl) (image_member_l e ei ef).mpr
  · rintro ⟨a,b,xa,yb,cmp⟩
    obtain ⟨a',xa',rfl⟩ := (gh_ub_left_digit_image Z W e ei ef hw hw' dc oκ pair space tree xf iw).mp xa
    obtain ⟨b',yb',rfl⟩ := (gh_ub_left_digit_image Z W e ei ef hw hw' dc oκ pair space tree yf iw).mp yb
    refine ⟨a',b',xa',yb',cmp.imp ?_ (image_member_l e ei ef).mp⟩
    intro eq
    obtain rfl := ei (W.1.eq_of_same_members _ _ eq)
    exact fun _ => Iff.rfl

#print axioms gh_ub_left_digit_image
#print axioms gh_ub_left_comparison_absolute


#print axioms gh_ub_anchored_branch_reflect
#print axioms gh_ub_leftmost_branch_image
end UltimateL.Intro.RankMarker
