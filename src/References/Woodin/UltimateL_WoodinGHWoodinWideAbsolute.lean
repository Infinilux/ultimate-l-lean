import UltimateL_WoodinGHWoodinWideCode
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! Full inner-image absoluteness for genuine Boolean codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
/-- A ranking into an actual ordinal excludes even new outer subsets
with no least member. -/
theorem gh_wide_wf_up {T R : N.Domain} (wf : Wf_rel_d T R) :
    Wf_rel_d (e.map T) (e.map R) := by
  obtain ⟨α,F,a,fn,onto,rank⟩ := wr_exists_l J W wf
  have a' := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp a
  have fn' := image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full fn
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  rintro Y yt ⟨v,vy⟩
  let A := e.map α
  let G := e.map F
  obtainₛ B,bb := ⟪β ∈ A | ∃ u ∈ Y, rd_entry0_sat_l(u,β,G)⟫ using I
  obtain ⟨γ,γα,vg⟩ := fn'.2.2 v (yt v vy)
  obtain ⟨β,bB,least⟩ := a'.wellOrder.least B (fun t tb => ((bb t).mp tb).1) ⟨γ,(bb γ).mpr ⟨γα,v,vy,vg⟩⟩
  obtain ⟨βα,u,uy,ub⟩ := (bb β).mp bB
  refine ⟨u,uy,fun t ty tu => ?_⟩
  obtain ⟨n,nt,rfl⟩ := (e.full T u).mp (yt u uy)
  obtain ⟨m,mt,rfl⟩ := (e.full T t).mp (yt t ty)
  obtain ⟨b,ba,rfl⟩ := (e.full α β).mp βα
  obtain ⟨c,ca,mc⟩ := fn.2.2 m mt
  have nb := (ent n b F).mpr ub
  have lt : N.mem c b := ((rank.2.2 n b nb).2 c).mpr ⟨m,c,mt,(ent m n R).mpr tu,mc,Or.inl rfl⟩
  have cb : M.mem (e.map c) B := (bb _).mpr ⟨e.mem.mpr ca,_,ty,(ent m c F).mp mc⟩
  rcases least _ cb with eq | bc
  · exact KP.mem_irrefl_d (ZF.modelsKP W) c ((e.inj (Z.1.eq_of_same_members _ _ eq)) ▸ lt)
  · exact KP.mem_irrefl_d (ZF.modelsKP W) c ((a.mem ca).transitive b (e.mem.mp bc) c lt)

theorem gh_wide_pack_up {c T R L B : N.Domain} (p : Bpack_d J c T R L B) :
    Bpack_d I (e.map c) (e.map T) (e.map R) (e.map L) (e.map B) := by
  obtain ⟨q,r,p,q',r'⟩ := p
  exact ⟨e.map q,e.map r,image_kpair_l e.map e.full p,image_kpair_l e.map e.full q',image_kpair_l e.map e.full r'⟩

theorem gh_wide_pack_pull {c : N.Domain} {T R L B : M.Domain}
    (p : Bpack_d I (e.map c) T R L B) :
    ∃ t r l b, Bpack_d J c t r l b ∧ e.map t = T ∧ e.map r = R ∧ e.map l = L ∧ e.map b = B := by
  obtain ⟨q,r,p,q',r'⟩ := p
  obtain ⟨t,q0,pc,eqt,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full p
  obtain ⟨r0,s,ps,eqr,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full q'
  obtain ⟨l,b,pl,eql,eqb⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full r'
  exact ⟨t,r0,l,b,⟨q0,s,pc,ps,pl⟩,eqt,eqr,eql,eqb⟩

theorem gh_wide_step_iff {w κ A s t : N.Domain} (hw : N.IsOmega w)
    (hw' : M.IsOmega (e.map w)) (fs : Fseq_space_d J w κ A)
    (sa : N.mem s A) (ta : N.mem t A) :
    Step_d J w s t ↔ Step_d I (e.map w) (e.map s) (e.map t) := by
  constructor
  · rintro ⟨a,end'⟩
    exact ⟨e.map a,(image_end_l W Z e.map e.inj e.full hw hw' fs ta sa).mp end'⟩
  · rintro ⟨a,end'⟩
    have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
    obtain ⟨_,_,tf⟩ := (fs' (e.map t)).mp (e.mem.mpr ta)
    obtain ⟨n,m,last⟩ := end'
    obtain ⟨b,bκ,rfl⟩ := (e.full κ a).mp (tf.output_mem_of_pairMember last.last_value)
    exact ⟨b,(image_end_l W Z e.map e.inj e.full hw hw' fs ta sa).mpr ⟨n,m,last⟩⟩

theorem gh_wide_btree_up {w κ A S T R L B : N.Domain} (hw : N.IsOmega w)
    (hw' : M.IsOmega (e.map w)) (fs : Fseq_space_d J w κ A)
    (c : Btree_d J w A S T R L B) :
    Btree_d I (e.map w) (e.map A) (e.map S) (e.map T) (e.map R) (e.map L) (e.map B) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  have neg := (image_subset_iff_l e.map e.inj e.full).mpr c.neg_sub
  refine ⟨image_tree_l e.map e.inj e.full c.tree,⟨?_,?_⟩,gh_wide_wf_up Z W e c.wf,?_,neg,⟨?_,?_⟩,?_,?_⟩
  · intro p pr
    obtain ⟨q,qr,rfl⟩ := (e.full R p).mp pr
    obtain ⟨a,b,ab⟩ := c.edges.1 q qr
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  · intro a b
    constructor
    · intro ba
      obtain ⟨u,v,uv,rfl,rfl⟩ := pull ba
      obtain ⟨vt,ut,step⟩ := (c.edges.2 v u).mp uv
      exact ⟨e.mem.mpr vt,e.mem.mpr ut,(gh_wide_step_iff Z W e hw hw' fs (c.tree.1 v vt) (c.tree.1 u ut)).mp step⟩
    · rintro ⟨aT,bt,step⟩
      obtain ⟨u,ut,rfl⟩ := (e.full T a).mp aT
      obtain ⟨v,vt,rfl⟩ := (e.full T b).mp bt
      exact (ent v u R).mp ((c.edges.2 u v).mpr ⟨ut,vt,(gh_wide_step_iff Z W e hw hw' fs (c.tree.1 u ut) (c.tree.1 v vt)).mpr step⟩)
  · obtain ⟨z,empty,zt⟩ := c.root
    exact ⟨e.map z,fun t tz => ((e.full z t).mp tz).elim fun a h => empty a h.1,e.mem.mpr zt⟩
  · intro p pb
    obtain ⟨q,qb,rfl⟩ := (e.full B p).mp pb
    obtain ⟨a,b,p⟩ := c.leaf_fn.1 q qb
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full p⟩
  · intro a b d ab ad
    obtain ⟨u,v,uv,rfl,rfl⟩ := pull ab
    obtain ⟨q,r,qr,eu,rfl⟩ := pull ad
    have eq := e.inj eu
    subst q
    exact congrArg e.map (c.leaf_fn.2 u v r uv qr)
  · intro a s as'
    obtain ⟨u,v,uv,rfl,rfl⟩ := pull as'
    obtain ⟨ut,vs,un,leaf⟩ := c.leaf u v uv
    refine ⟨e.mem.mpr ut,e.mem.mpr vs,fun h => un (e.mem.mp h),fun b bt ba => ?_⟩
    obtain ⟨t,tt,rfl⟩ := (e.full T b).mp bt
    exact leaf t tt ((ent t u R).mpr ba)
  · intro a al
    obtain ⟨u,ul,rfl⟩ := (e.full L a).mp al
    obtain ⟨v,vt,vu,uniq⟩ := c.neg u ul
    refine ⟨e.map v,e.mem.mpr vt,(ent v u R).mp vu,fun t tt tu => ?_⟩
    obtain ⟨q,qt,rfl⟩ := (e.full T t).mp tt
    exact congrArg e.map (uniq q qt ((ent q u R).mpr tu))

#print axioms gh_wide_wf_up
#print axioms gh_wide_btree_up

/-- A valid outer code on old nodes is already valid in the inner
model; this direction never uses equality of power sets. -/
theorem gh_wide_btree_down {w κ A S T R L B : N.Domain} (hw : N.IsOmega w)
    (hw' : M.IsOmega (e.map w)) (fs : Fseq_space_d J w κ A)
    (c : Btree_d I (e.map w) (e.map A) (e.map S) (e.map T) (e.map R) (e.map L) (e.map B)) :
    Btree_d J w A S T R L B := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have sub := @image_subset_iff_l N M e.map e.inj e.full
  have tree : Tree_d A T := ⟨(sub ..).mp c.tree.1,fun s st t ta ts => e.mem.mp
    (c.tree.2 _ (e.mem.mpr st) _ (e.mem.mpr ta) ((sub ..).mpr ts))⟩
  refine ⟨tree,⟨?_,?_⟩,?_,?_,(sub ..).mp c.neg_sub,⟨?_,?_⟩,?_,?_⟩
  · intro p pr
    obtain ⟨a,b,ab⟩ := c.edges.1 _ (e.mem.mpr pr)
    obtain ⟨u,v,p,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
    exact ⟨u,v,p⟩
  · intro a b
    constructor
    · intro ba
      obtain ⟨at',bt,step⟩ := (c.edges.2 _ _).mp ((ent b a R).mp ba)
      exact ⟨e.mem.mp at',e.mem.mp bt,(gh_wide_step_iff Z W e hw hw' fs (tree.1 a (e.mem.mp at')) (tree.1 b (e.mem.mp bt))).mpr step⟩
    · rintro ⟨aT,bT,step⟩
      exact (ent b a R).mpr ((c.edges.2 _ _).mpr ⟨e.mem.mpr aT,e.mem.mpr bT,
        (gh_wide_step_iff Z W e hw hw' fs (tree.1 a aT) (tree.1 b bT)).mp step⟩)
  · rintro Y yt ⟨v,vy⟩
    obtain ⟨u,uy,least⟩ := c.wf (e.map Y) ((sub ..).mpr yt) ⟨_,e.mem.mpr vy⟩
    obtain ⟨a,ay,rfl⟩ := (e.full Y u).mp uy
    exact ⟨a,ay,fun b by' ba => least _ (e.mem.mpr by') ((ent b a R).mp ba)⟩
  · obtain ⟨z,empty,zt⟩ := c.root
    obtain ⟨u,ut,rfl⟩ := (e.full T z).mp zt
    exact ⟨u,fun a au => empty _ (e.mem.mpr au),ut⟩
  · intro p pb
    obtain ⟨a,b,ab⟩ := c.leaf_fn.1 _ (e.mem.mpr pb)
    obtain ⟨u,v,p,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
    exact ⟨u,v,p⟩
  · intro a b d ab ad
    exact e.inj (c.leaf_fn.2 _ _ _ ((ent a b B).mp ab) ((ent a d B).mp ad))
  · intro a s as'
    obtain ⟨aT,sS,aL,leaf⟩ := c.leaf _ _ ((ent a s B).mp as')
    exact ⟨e.mem.mp aT,e.mem.mp sS,fun al => aL (e.mem.mpr al),fun b bt ba => leaf _ (e.mem.mpr bt) ((ent b a R).mp ba)⟩
  · intro a al
    obtain ⟨b,bt,ba,uniq⟩ := c.neg _ (e.mem.mpr al)
    obtain ⟨u,ut,rfl⟩ := (e.full T b).mp bt
    exact ⟨u,ut,(ent u a R).mpr ba,fun v vt va => e.inj (uniq _ (e.mem.mpr vt) ((ent v a R).mp va))⟩

/-- Literal Boolean-code validity is absolute for full-ordinal
inner maps with exactly the same old natural numbers and basic labels. -/
theorem gh_wide_code_absolute {w S c : N.Domain} (hw : N.IsOmega w)
    (hw' : M.IsOmega (e.map w))
    (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a) :
    GhWideCode W w S c ↔ GhWideCode Z (e.map w) (e.map S) (e.map c) := by
  constructor
  · rintro ⟨κ,A,o,fs,T,R,L,B,p,tree⟩
    exact ⟨e.map κ,e.map A,(KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp o,
      image_fseq_l W Z e.map e.inj e.full hw hw' fs,
      e.map T,e.map R,e.map L,e.map B,gh_wide_pack_up Z W e p,gh_wide_btree_up Z W e hw hw' fs tree⟩
  · rintro ⟨κ,A,o,fs,T,R,L,B,p,tree⟩
    obtain ⟨k,rfl⟩ := ontoOrd κ o
    obtain ⟨a,fa⟩ := ZF.fseq_space_exists_l J W hw k
    have fa' := image_fseq_l W Z e.map e.inj e.full hw hw' fa
    have aeq := Z.1.eq_of_same_members A (e.map a) (fun t => (fs t).trans (fa' t).symm)
    subst A
    obtain ⟨t,r,l,b,p',rfl,rfl,rfl,rfl⟩ := gh_wide_pack_pull Z W e p
    exact ⟨k,a,(KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mpr o,fa,
      t,r,l,b,p',gh_wide_btree_down Z W e hw hw' fa tree⟩

theorem gh_wide_read_absolute {w S c x : N.Domain} (hw : N.IsOmega w)
    (hw' : M.IsOmega (e.map w)) (code : GhWideCode W w S c) :
    GhWideCodeRead W w S c x ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) (e.map x) := by
  obtain ⟨κ,A,o,fs,T,R,L,B,p,tree⟩ := code
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have tree' := gh_wide_btree_up Z W e hw hw' fs tree
  have p' := gh_wide_pack_up Z W e p
  have bc : Bcode_d J w A S c := ⟨T,R,L,B,p,tree⟩
  have bc' : Bcode_d I (e.map w) (e.map A) (e.map S) (e.map c) := ⟨_,_,_,_,p',tree'⟩
  have v' : GhWideCode Z (e.map w) (e.map S) (e.map c) :=
    ⟨_,_,(KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp o,fs',bc'⟩
  obtain ⟨z,empty,_⟩ := tree.root
  obtain ⟨V,ev,uniq⟩ := bsem_exists_unique_l J W tree.wf L B x
  have ev' := gh_infinitary_eval_up Z W e ev
  have empty' t : ¬ M.mem t (e.map z) := fun tz => ((e.full z t).mp tz).elim fun a h => empty a h.1
  exact (gh_wide_code_read_iff W bc ⟨κ,A,o,fs,bc⟩).trans
    ((bsat_root_l J W p tree ev empty).trans (e.mem.symm.trans
      ((bsat_root_l I Z p' tree' ev' empty').symm.trans (gh_wide_code_read_iff Z bc' v').symm)))

#print axioms gh_wide_code_absolute
#print axioms gh_wide_read_absolute

end UltimateL.Intro.RankMarker
