import UltimateL_WoodinGHOrdinalSuslinCode
import UltimateL_WoodinGHTraceScaleJoin
import UltimateL_WoodinGHPathPair
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage

/-! A parameter-free dictionary for Suslin tree nodes. Both finite
coordinates, including their internal lengths, have canonical ordinal
codes. The alphabet is stored with a separate tag. The decoder therefore
needs only the ordinal subset and the test real, not a constructible
enumeration or an ordinal-alphabet parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhPureTreeNode / ghPureTreeNode_m (w α s c) in M using I :=
  ⟪∃ n ∈ w, ∃ v a p q, fn0_sat_l(n,w,v) ∧ fn0_sat_l(n,α,a) ∧ Td_zip_d(v,a,s) ∧
      oc_seq_sat_l(w,v,p) ∧ oc_seq_sat_l(w,a,q) ∧ oc_pair_sat_l(p,q,c)⟫

private theorem node_exists {w α Q F s : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F) (hs : M.mem s F) :
    ∃ c, GhPureTreeNode Z w α s c := by
  obtain ⟨n,nw,fn⟩ := (fs s).mp hs
  obtain ⟨v,a,vf,af,zip⟩ := gh_unpack Z prod (fn0_of_function_l K fn)
  have sv := fn0_function_l K vf
  have sa := fn0_function_l K af
  have on := hw.members_areOrdinals K n nw
  obtain ⟨p,hp⟩ := oc_seq_exists_l I Z nw
    (show M.IsOrdinalValuedSequence I v n from ⟨⟨on,sv.1,sv.2.1⟩,fun _ _ _ iy =>
      (hw.isOrdinal K).mem (sv.output_mem_of_pairMember iy)⟩)
  obtain ⟨q,hq⟩ := oc_seq_exists_l I Z nw
    (show M.IsOrdinalValuedSequence I a n from ⟨⟨on,sa.1,sa.2.1⟩,fun _ _ _ iy =>
      oa.mem (sa.output_mem_of_pairMember iy)⟩)
  obtain ⟨c,hc⟩ := oc_pair_exists_l I Z (oc_seq_ordinal_l I Z hp) (oc_seq_ordinal_l I Z hq)
  exact ⟨c,n,nw,v,a,p,q,vf,af,zip,hp,hq,hc⟩

private theorem node_unique {w α s c d : M.Domain}
    (hc : GhPureTreeNode Z w α s c) (hd : GhPureTreeNode Z w α s d) : c=d := by
  obtain ⟨n,_,v,a,p,q,vf,af,z,hp,hq,cp⟩ := hc
  obtain ⟨m,_,v',a',p',q',vf',af',z',hp',hq',dp⟩ := hd
  have ev := (fn0_function_l K vf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K vf').1.1
    (fun i u => ((gh_path_left Z vf af z).2 i u).trans ((gh_path_left Z vf' af' z').2 i u).symm)
  have ea := (fn0_function_l K af).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K af').1.1
    (fun i u => ((gh_path_right Z vf af z).2 i u).trans ((gh_path_right Z vf' af' z').2 i u).symm)
  subst v' a'
  obtain rfl := oc_seq_unique_l I Z hp hp'
  obtain rfl := oc_seq_unique_l I Z hq hq'
  exact oc_pair_unique_l I Z cp dp

private theorem node_inj {w α s t c : M.Domain} (hw : M.IsOmega w)
    (rs : M.IsSetRelation I s) (rt : M.IsSetRelation I t)
    (hs : GhPureTreeNode Z w α s c) (ht : GhPureTreeNode Z w α t c) : s=t := by
  obtain ⟨_,_,v,a,_,_,_,_,z,hp,hq,cp⟩ := hs
  obtain ⟨_,_,v',a',_,_,_,_,z',hp',hq',dp⟩ := ht
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z cp dp
  obtain rfl := oc_seq_injective_l I Z hw hp hp'
  obtain rfl := oc_seq_injective_l I Z hw hq hq'
  exact rs.eq_of_pairMember_iff Z.1 rt fun i u => (z i u).trans (z' i u).symm

private theorem node_image (W : N.Models ZF) (e : FullMap M N) {w α s c} (hw : M.IsOmega w)
    (rs : M.IsSetRelation I s) (node : GhPureTreeNode Z w α s c) :
    GhPureTreeNode W (e.map w) (e.map α) (e.map s) (e.map c) := by
  obtain ⟨n,nw,v,a,p,q,vf,af,zip,hp,hq,cp⟩ := node
  exact ⟨e.map n,e.mem.mpr nw,e.map v,e.map a,e.map p,e.map q,
    (rq_fn_image_l Z W e.map e.inj e.full ..).mp vf,(rq_fn_image_l Z W e.map e.inj e.full ..).mp af,
    (rq_zip_image_l Z W e.map e.inj e.full (fn0_function_l K vf).1.1 (fn0_function_l K af).1.1 rs).mp zip,
    oc_seq_image_l Z W e.map e.inj e.full hw hp,oc_seq_image_l Z W e.map e.inj e.full hw hq,
    oc_pair_image_l Z W e.map e.inj e.full cp⟩

set_predicate GhPureTreeTag / ghPureTreeTag_m (w α o s j) in M using Z, Z.1, I :=
  ⟪∃ c, GhPureTreeNode(w,α,s,c) ∧ oc_pair_sat_l(o,c,j)⟫

private theorem tag_exists {w α Q F o s : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (oo : M.IsOrdinal o) (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F)
    (sf : M.mem s F) : ∃ j, GhPureTreeTag Z w α o s j := by
  obtain ⟨c,cc⟩ := node_exists Z hw oa prod fs sf
  have typeC : M.IsOrdinal c := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pair⟩ := cc
    exact (oc_pair_types_l I Z pair).2.2
  obtain ⟨j,hj⟩ := oc_pair_exists_l I Z oo typeC
  exact ⟨j,c,cc,hj⟩

private theorem tag_unique {w α o s j l : M.Domain}
    (h : GhPureTreeTag Z w α o s j) (g : GhPureTreeTag Z w α o s l) : j=l := by
  obtain ⟨c,hc,pc⟩ := h
  obtain ⟨d,hd,pd⟩ := g
  obtain rfl := node_unique Z hc hd
  exact oc_pair_unique_l I Z pc pd

private theorem tag_image (W : N.Models ZF) (e : FullMap M N) {w α o s j} (hw : M.IsOmega w)
    (rs : M.IsSetRelation I s) (node : GhPureTreeTag Z w α o s j) :
    GhPureTreeTag W (e.map w) (e.map α) (e.map o) (e.map s) (e.map j) := by
  obtain ⟨c,hc,hj⟩ := node
  exact ⟨e.map c,node_image Z W e hw rs hc,oc_pair_image_l Z W e.map e.inj e.full hj⟩

/-- Metadata are recognizable by the zero tag; each actual node has one
canonical one-tagged ordinal independent of the tree and of choice. -/
private structure TreeCodeSpec (w α F T z o C : M.Domain) : Prop where
  zero : ∀ i, ¬ M.mem i z
  succ : M.SuccessorOf o z
  alphabet : ∀ a j, Oc_pair_d I z a j → (M.mem j C ↔ a=α)
  node : ∀ s j, M.mem s F → GhPureTreeTag Z w α o s j → (M.mem j C ↔ M.mem s T)

private theorem code_exists {w α Q F T : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F)
    (sub : M.MemberSubset T F) :
    ∃ τ C z o, M.IsOrdinal τ ∧ M.MemberSubset C τ ∧ TreeCodeSpec Z w α F T z o C := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,suc,ow⟩ := hw.1.2 z zw
  have oo := hw.members_areOrdinals K o ow
  have ne : z ≠ o := fun eq => hz z (eq ▸ suc.predecessor_mem)
  obtain ⟨m,hm⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals K z zw) oa
  obtainₛ E,er,G,_gf,_gr := ⟪s ∈ T ↦ j | GhPureTreeTag(w,α,o,s,j)⟫ using I
  case total => exact fun s st => tag_exists Z hw oa oo prod fs (sub s st)
  case unique => exact fun _ _ _ _ h g => tag_unique Z h g
  obtainₛ C,cut := ⟪E ∪ {m}⟫
  obtainₛ U,un := ⟪{C}⟫
  obtain ⟨τ,ot,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) U
  have rel s (sf : M.mem s F) : M.IsSetRelation I s := by
    obtain ⟨_,_,f⟩ := (fs s).mp sf
    exact f.1.1
  refine ⟨τ,C,z,o,ot,?_,hz,suc,?_,?_⟩
  · intro j jc
    apply bound C ((un C).mpr rfl) j jc
    rcases (cut j).mp jc with je|rfl
    · obtain ⟨_,_,_,_,h⟩ := (er j).mp je
      exact (oc_pair_types_l I Z h).2.2
    · exact (oc_pair_types_l I Z hm).2.2
  · intro a j h
    constructor
    · intro jc
      rcases (cut j).mp jc with je|rfl
      · obtain ⟨_,_,_,_,g⟩ := (er j).mp je
        exact (ne (oc_pair_injective_l I Z h g).1).elim
      · exact (oc_pair_injective_l I Z h hm).2
    · rintro rfl
      exact (cut j).mpr (.inr (oc_pair_unique_l I Z h hm))
  · intro s j sf h
    constructor
    · intro jc
      rcases (cut j).mp jc with je|rfl
      · obtain ⟨t,tt,c,hc,g⟩ := (er j).mp je
        obtain ⟨d,hd,k⟩ := h
        obtain rfl := (oc_pair_injective_l I Z g k).2
        exact node_inj Z hw (rel t (sub t tt)) (rel s sf) hc hd ▸ tt
      · obtain ⟨_,_,g⟩ := h
        exact (ne (oc_pair_injective_l I Z hm g).1).elim
    · intro st
      exact (cut j).mpr (.inl ((er j).mpr ⟨s,st,h⟩))

/-- A single two-place object-language formula: no external tree,
alphabet, dictionary, or ordinal is a third parameter. -/
set_predicate GhPureTreeHit / ghPureTreeHit_m (C x) in M using Z, Z.1, I :=
  ⟪∃ w α z o m Q F T, Formula.satisfies_isOmega_iff(w) ∧ (∀ i, i ∉ z) ∧
    Formula.satisfies_isSuccessor_iff(o,z) ∧ oc_pair_sat_l(z,α,m) ∧ m ∈ C ∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,α) ∧ fseq_space_sat_l(w,Q,F) ∧
    (∀ s, s ∈ T ↔ s ∈ F ∧ ∃ j ∈ C, GhPureTreeTag(w,α,o,s,j)) ∧
    tp_projection_sat_l(w,w,Q,F,T,x)⟫

private theorem full_decodes (W : N.Models ZF) (e : FullMap N M)
    {w α z o Q F C x : N.Domain} {T : M.Domain} (hw : N.IsOmega w) (oa : N.IsOrdinal α)
    (prod : N.IsCartesianProduct (kp_pair_l (ZF.modelsKP W)) Q w α)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP W)) w Q F) (tree : Tree_d (M:=M) (e.map F) T)
    (spec : TreeCodeSpec Z (e.map w) (e.map α) (e.map F) T (e.map z) (e.map o) (e.map C))
    (hz : ∀ i, ¬ N.mem i z) (so : N.SuccessorOf o z) (oz : N.IsOrdinal z) (oo : N.IsOrdinal o) :
    GhPureTreeHit W C x ↔ Tp_projection_d I (e.map w) (e.map w) (e.map Q) (e.map F) T (e.map x) := by
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have ff := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have rel s (sf : N.mem s F) : N.IsSetRelation J s := by
    obtain ⟨_,_,f⟩ := (fs s).mp sf
    exact f.1.1
  obtainₛ t,cut := ⟪s ∈ F | ∃ j ∈ C, GhPureTreeTag(w,α,o,s,j)⟫
  have rd s (sf : N.mem s F) :
      (∃ j, N.mem j C ∧ GhPureTreeTag W w α o s j) ↔ M.mem (e.map s) T := by
    constructor
    · rintro ⟨j,jc,hj⟩
      exact (spec.node _ _ (e.mem.mpr sf) (tag_image W Z e hw (rel s sf) hj)).mp (e.mem.mpr jc)
    · intro st
      obtain ⟨j,hj⟩ := tag_exists W hw oa oo prod fs sf
      exact ⟨j,e.mem.mp ((spec.node _ _ (e.mem.mpr sf) (tag_image W Z e hw (rel s sf) hj)).mpr st),hj⟩
  have same : e.map t = T := by
    apply Z.1.eq_of_same_members
    intro s
    constructor
    · intro st
      obtain ⟨a,at',rfl⟩ := (e.full t s).mp st
      obtain ⟨sf,yes⟩ := (cut a).mp at'
      exact (rd a sf).mp yes
    · intro st
      obtain ⟨a,sf,rfl⟩ := (e.full F s).mp (tree.1 s st)
      exact e.mem.mpr ((cut a).mpr ⟨sf,(rd a sf).mpr st⟩)
  subst T
  have tr : Tree_d (M:=N) F t := by
    refine ⟨fun s st => (cut s |>.mp st).1,?_⟩
    intro s st b bf bs
    exact e.mem.mp (tree.2 _ (e.mem.mpr st) _ (e.mem.mpr bf) ((image_subset_iff_l e.map e.inj e.full).mpr bs))
  have proj := gh_ordinal_tree_projection_absolute W Z e (x:=x) hw oa prod fs ff tr
  constructor
  · rintro ⟨v,a,z',o',m,q,f,u,ov,zero,succ,pm,mc,pair,word,nodes,hit⟩
    obtain rfl : v=w := ov.eq_l W.1 hw
    obtain rfl : z'=z := W.1.eq_of_empty_l zero hz
    obtain rfl : o'=o := Structure.SuccessorOf.eq W.1 succ so
    obtain rfl : a=α := e.inj ((spec.alphabet _ _ (oc_pair_image_l W Z e.map e.inj e.full pm)).mp (e.mem.mpr mc))
    obtain rfl : q=Q := W.1.eq_of_same_members _ _ fun p => (pair p).trans (prod p).symm
    obtain rfl : f=F := W.1.eq_of_same_members _ _ fun s => (word s).trans (fs s).symm
    obtain rfl : u=t := W.1.eq_of_same_members _ _ fun s => (nodes s).trans (cut s).symm
    exact proj.mp hit
  · intro hit
    obtain ⟨m,pm⟩ := oc_pair_exists_l J W oz oa
    exact ⟨w,α,z,o,m,Q,F,t,hw,hz,so,pm,e.mem.mp ((spec.alphabet _ _
      (oc_pair_image_l W Z e.map e.inj e.full pm)).mpr rfl),prod,fs,cut,proj.mpr hit⟩

/-- Read the fixed binary formula inside the actual L(C,x). The seed
argument names its transitive base; it is not a parameter to the formula. -/
def GhPureTreeRead (C x S : M.Domain) (seed : Seed (M:=M) C x S) : Prop :=
  GhPureTreeHit (la_model_zf_l S Z seed.transitive)
    (⟨C,seed.contains_left Z⟩ : (relativeModel Z S).Domain) ⟨x,seed.contains_right Z⟩

/-- Every ordinal Suslin tree, with no restriction on its alphabet,
has a genuine two-parameter infinity-Borel definition in ZF.
This does not assert a bound below the Theta of any smaller AD model. -/
theorem gh_pure_ordinal_tree_code {w α Q F T : M.Domain} (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) (tree : Tree_d (M:=M) F T) :
    ∃ τ C, M.IsOrdinal τ ∧ M.MemberSubset C τ ∧ ∀ x S (seed : Seed (M:=M) C x S),
      (Tp_projection_d I w w Q F T x ↔ GhPureTreeRead Z C x S seed) := by
  obtain ⟨τ,C,z,o,ot,sub,spec⟩ := code_exists Z hw oa prod fs tree.1
  refine ⟨τ,C,ot,sub,?_⟩
  intro x S seed
  let L := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let a : L.Domain := ⟨α,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive oa⟩
  let c : L.Domain := ⟨C,seed.contains_left Z⟩
  let y : L.Domain := ⟨x,seed.contains_right Z⟩
  have ao : L.IsOrdinal a := (KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have hv' := image_omega_kp_l e.map e.inj e.full W K hv
  have ev : e.map v=w := hv'.eq_l Z.1 hw
  obtain ⟨z',hz,zw⟩ := hv.1.1
  obtain ⟨o',so,ow⟩ := hv.1.2 z' zw
  have ez : e.map z'=z := Z.1.eq_of_empty_l (fun i hi => ((e.full z' i).mp hi).elim fun b h =>
    hz b h.1) spec.zero
  have eo : e.map o'=o := Structure.SuccessorOf.eq Z.1 (ez ▸
    (image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 so)) spec.succ
  obtain ⟨q,pq⟩ := ZF.exists_cartesianProduct W J v a
  have pq' : M.IsCartesianProduct I (e.map q) (e.map v) α := image_product_l e.map e.inj e.full pq
  rw [ev] at pq'
  have eq : e.map q=Q := Z.1.eq_of_same_members _ _ fun s => (pq' s).trans (prod s).symm
  obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l J W hv q
  have ff' := image_fseq_l W Z e.map e.inj e.full hv hv' ff
  rw [ev,eq] at ff'
  have ef : e.map f=F := Z.1.eq_of_same_members _ _ fun s => (ff' s).trans (fs s).symm
  have r := full_decodes Z W e (w:=v) (α:=a) (z:=z') (o:=o') (Q:=q) (F:=f) (C:=c) (x:=y)
    hv ao pq ff (ef.symm ▸ tree) (by simpa only [ev,ef,ez,eo] using spec) hz so
    (hv.members_areOrdinals k z' zw) (hv.members_areOrdinals k o' ow)
  rw [ev,eq,ef] at r
  exact r.symm

#print axioms gh_pure_ordinal_tree_code

/-- In particular, the actual topological UB generator gets a
standard ordinal-subset and one binary definition already in ambient
ZFC, independent of strong-cardinal/scale hypotheses. -/
theorem gh_pure_ub_generator_code (C : M.Models ZFC) {w R A : M.Domain}
    (real : Baire_d (pairs C) w R) (ub : UniversalBaire (M:=M) w R A) :
    ∃ τ D, M.IsOrdinal τ ∧ M.MemberSubset D τ ∧ ∀ x, M.mem x R →
      ∀ S (seed : Seed (M:=M) D x S), (M.mem x A ↔ GhPureTreeRead (ZFC.models_zf_l C) D x S seed) := by
  let W := ZFC.models_zf_l C
  obtainₛ p,emp := ⟪∅[M]⟫
  have ord : Cond_order_d M p p p := ⟨fun _ hx => (emp _ hx).elim,
    fun _ _ _ hx => (emp _ hx).elim,fun _ hx => (emp _ hx).elim⟩
  obtain ⟨α,Q,F,T,_,oa,pq,fs,tr,_,law,_⟩ := FMW.top_tree W C real ub p p ord
  obtain ⟨τ,D,ot,sub,rd⟩ := gh_pure_ordinal_tree_code W real.1 oa pq fs tr
  exact ⟨τ,D,ot,sub,fun x xr S seed =>
    (law x (fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp xr))).1.symm.trans (rd x S seed)⟩

#print axioms gh_pure_ub_generator_code

/-- Combine the actual trace scale construction with the parameter-free
dictionary: the resulting code and its interpretation both live in D.
It is not asserted that the same ordinal subset is in L(A,R). -/
theorem gh_trace_pure_code_of_ub_scale (C : M.Models ZFC) {w R Γ S : M.Domain}
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (t : Seed (M:=M) Γ R S) :
    let V := ZFC.models_zf_l C
    let D := relativeModel V S
    let W := la_model_zf_l S V t.transitive
    ∀ B : D.Domain, D.MemberSubset B (t.real V) → GhIndividuallyUBScale C w R B.val →
      ∃ τ H : D.Domain, D.IsOrdinal τ ∧ D.MemberSubset H τ ∧ ∀ x Y (h : Seed (M:=D) H x Y),
        (D.mem x B ↔ GhPureTreeRead W H x Y h) := by
  intro V D W B br scale
  obtain ⟨v,θ,Q,F,T,baire,ord,prod,fs,tree,read⟩ := gh_trace_suslin_of_ub_scale C real top tr t B br scale
  obtain ⟨τ,H,ot,hs,rd⟩ := gh_pure_ordinal_tree_code W baire.1 ord prod fs tree
  exact ⟨τ,H,ot,hs,fun x Y h => (read x).symm.trans (rd x Y h)⟩

#print axioms gh_trace_pure_code_of_ub_scale

end UltimateL.Intro.RankMarker
