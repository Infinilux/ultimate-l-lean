import UltimateL_WoodinIssue30RankPackets

/-!
# Issue 30: finite clash test on actual S-nodes

A state consists of a length n, two actual S-nodes of that length,
and two natural-valued words u,v. They approximate the two directions
of the putative isomorphism between the strict predecessor sets of
the designated indices a,b. Mates outside n are checked later. A
fixed digit d is already different. Edges extend both nodes, both
words and the length. No branch, label real, generic, ordinal position
or truth predicate occurs in the test.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Width / issue30Width_m (n s) in M :=
  ⟪∀ i, i ∈ n ↔ ∃ b, entry_sat_l(i,b,s)⟫

set_predicate Issue30Extends / issue30Extends_m (n t t') in M :=
  ⟪∃ x r A R F y s B T D,
    Issue30Pack(t,x,r,A,R,F) ∧ Issue30Pack(t',y,s,B,T,D) ∧
    x ⊆ y ∧ r ⊆ s ∧
    (∀ i ∈ n, i ∈ A ↔ i ∈ B) ∧
    (∀ i ∈ n, ∀ j ∈ n, entry_sat_l(i,j,R) ↔ entry_sat_l(i,j,T)) ∧
    (∀ i ∈ n, ∀ z y', entry_sat_l(i,z,F) → entry_sat_l(i,y',D) → z ⊆ y')⟫

set_predicate Issue30Align / issue30Align_m (n a b R T u v) in M :=
  ⟪(∀ i ∈ n, ∀ j ∈ n, (entry_sat_l(i,a,R) ∧ entry_sat_l(i,j,u)) ↔
      (entry_sat_l(j,b,T) ∧ entry_sat_l(j,i,v))) ∧
    (∀ i ∈ n, ∀ j ∈ n, ∀ l ∈ n, ∀ r ∈ n,
      entry_sat_l(i,a,R) → entry_sat_l(i,j,u) → entry_sat_l(l,a,R) → entry_sat_l(l,r,u) →
        (entry_sat_l(i,l,R) ↔ entry_sat_l(j,r,T)))⟫

set_predicate Issue30Clash / issue30Clash_m (a b d n t s u v) in M using (Extensional M) :=
  ⟪a ∈ n ∧ b ∈ n ∧ d ∈ n ∧ Issue30Width(n,u) ∧ Issue30Width(n,v) ∧
    ∃ x r A R F q B T D z y i j,
      Issue30Pack(t,x,r,A,R,F) ∧ Issue30Pack(s,x,q,B,T,D) ∧
      Issue30Width(n,x) ∧ Issue30Width(n,r) ∧ Issue30Width(n,q) ∧
      a ∈ A ∧ b ∈ B ∧ entry_sat_l(a,z,F) ∧ entry_sat_l(b,y,D) ∧
      entry_sat_l(d,i,z) ∧ entry_sat_l(d,j,y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧
      Issue30Align(n,a,b,R,T,u,v)⟫

set_predicate Issue30BadStep / issue30BadStep_m (a b d x y) in M using (Extensional M) :=
  ⟪∃ n t s u v m t' s' u' v',
    Issue30Pack(x,n,t,s,u,v) ∧ Issue30Pack(y,m,t',s',u',v') ∧
    n ∈ m ∧ u ⊆ u' ∧ v ⊆ v' ∧ Issue30Extends(n,t,t') ∧ Issue30Extends(n,s,s') ∧
    Issue30Clash(a,b,d,n,t,s,u,v)⟫

section
variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
include Z ZN

private theorem width_pull {n s : M.Domain}
    (h : Issue30Width (M:=N) (k.map n) (k.map s)) :
    Issue30Width (M:=M) n s := by
  intro i
  constructor
  · intro hi
    obtain ⟨b,hb⟩ := (h _).mp (k.mem.mpr hi)
    obtain ⟨j,c,v,eq,_⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full hb
    exact ⟨c,k.inj eq ▸ v⟩
  · rintro ⟨b,hb⟩
    exact k.mem.mp ((h _).mpr ⟨_,(image_entry_iff_l k.map k.inj k.full
      (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp hb⟩)

private theorem extends_pull {n t t' : M.Domain}
    (h : Issue30Extends (M:=N) (k.map n) (k.map t) (k.map t')) :
    Issue30Extends (M:=M) n t t' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,xy,rs,ab,rt,fd⟩ := h
  obtain ⟨x,r,A,R,F,px,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  obtain ⟨y,s,B,T,D,py,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k q
  have inc := @image_subset_iff_l M N k.map k.inj k.full
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨x,r,A,R,F,y,s,B,T,D,px,py,(@inc _ _).mp xy,(@inc _ _).mp rs,?_,?_,?_⟩
  · exact fun i hi => k.mem.symm.trans ((ab _ (k.mem.mpr hi)).trans k.mem)
  · exact fun i hi j hj => (edge _ _ _).trans
      ((rt _ (k.mem.mpr hi) _ (k.mem.mpr hj)).trans (edge _ _ _).symm)
  · exact fun i hi z y' fz dy => (@inc _ _).mp (fd _ (k.mem.mpr hi) _ _
      ((edge _ _ _).mp fz) ((edge _ _ _).mp dy))

private theorem align_pull {n a b R T u v : M.Domain}
    (h : Issue30Align (M:=N) (k.map n) (k.map a) (k.map b) (k.map R) (k.map T)
      (k.map u) (k.map v)) : Issue30Align (M:=M) n a b R T u v := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · intro i hi j hj
    exact (and_congr (edge _ _ _) (edge _ _ _)).trans
      ((h.1 _ (k.mem.mpr hi) _ (k.mem.mpr hj)).trans
        (and_congr (edge _ _ _).symm (edge _ _ _).symm))
  · intro i hi j hj l hl r hr ia ij la lr
    exact (edge _ _ _).trans ((h.2 _ (k.mem.mpr hi) _ (k.mem.mpr hj) _ (k.mem.mpr hl)
      _ (k.mem.mpr hr) ((edge _ _ _).mp ia) ((edge _ _ _).mp ij)
      ((edge _ _ _).mp la) ((edge _ _ _).mp lr)).trans (edge _ _ _).symm)


private theorem value_pull {a f : M.Domain} {x : N.Domain}
    (e : Entry_d N (k.map a) x (k.map f)) :
    ∃ b, Entry_d M a b f ∧ k.map b = x := by
  obtain ⟨c,b,code,hc,hb⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full e
  exact ⟨b,k.inj hc ▸ code,hb⟩

private theorem clash_pull {a b d n t s u v : M.Domain}
    (h : Issue30Clash (M:=N) (k.map a) (k.map b) (k.map d) (k.map n)
      (k.map t) (k.map s) (k.map u) (k.map v)) :
    Issue30Clash (M:=M) a b d n t s u v := by
  obtain ⟨an,bn,dn,wu,wv,_,_,_,_,_,_,_,_,_,_,_,_,_,pt,ps,wx,wr,wq,aa,bb,az,by',di,dj,ne,al⟩ := h
  obtain ⟨x,r,A,R,F,p,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k pt
  obtain ⟨x',q,B,T,D,l,eq,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k ps
  obtain rfl := k.inj eq
  obtain ⟨z,ez,rfl⟩ := value_pull Z ZN k az
  obtain ⟨y,ey,rfl⟩ := value_pull Z ZN k by'
  obtain ⟨i,ei,rfl⟩ := value_pull Z ZN k di
  obtain ⟨j,ej,rfl⟩ := value_pull Z ZN k dj
  exact ⟨k.mem.mp an,k.mem.mp bn,k.mem.mp dn,width_pull Z ZN k wu,width_pull Z ZN k wv,
    _,r,A,R,F,q,B,T,D,z,y,i,j,p,l,width_pull Z ZN k wx,width_pull Z ZN k wr,
    width_pull Z ZN k wq,k.mem.mp aa,k.mem.mp bb,ez,ey,ei,ej,
    fun e => ne (congrArg k.map e),align_pull Z ZN k al⟩

theorem issue30_bad_step_pull {a b d x y : M.Domain}
    (h : Issue30BadStep (M:=N) (k.map a) (k.map b) (k.map d) (k.map x) (k.map y)) :
    Issue30BadStep (M:=M) a b d x y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,nm,uu,vv,tt,ss,cl⟩ := h
  obtain ⟨n,t,s,u,v,px,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  obtain ⟨m,t',s',u',v',py,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k q
  exact ⟨n,t,s,u,v,m,t',s',u',v',px,py,k.mem.mp nm,
    (image_subset_iff_l k.map k.inj k.full).mp uu,(image_subset_iff_l k.map k.inj k.full).mp vv,
    extends_pull Z ZN k tt,extends_pull Z ZN k ss,clash_pull Z ZN k cl⟩
end

set_predicate Issue30Blocked / issue30Blocked_m (w S L a b d) in M using Z.1 :=
  ⟪∃ X R, Issue30Pool(w,S,L,X) ∧
    (∀ x ∈ X, ∀ y ∈ X, Issue30BadStep(a,b,d,x,y) → entry_sat_l(y,x,R)) ∧ Wf_rel_d(X,R)⟫

include Z in
theorem issue30_blocked_image {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w S L a b d : M.Domain}
    (block : Issue30Blocked (M:=M) w S L a b d) :
    Issue30Blocked (M:=N) (k.map w) (k.map S) (k.map L) (k.map a) (k.map b) (k.map d) := by
  obtain ⟨X,R,pool,relation,wf⟩ := block
  refine ⟨k.map X,k.map R,?_,?_,issue30_wf_image Z ZN k wf⟩
  · intro y
    constructor
    · intro yx
      obtain ⟨x,hx,rfl⟩ := (k.full X y).mp yx
      obtain ⟨n,hn,t,ht,s,hs,u,hu,v,hv,pack⟩ := (pool x).mp hx
      exact ⟨_,k.mem.mpr hn,_,k.mem.mpr ht,_,k.mem.mpr hs,_,k.mem.mpr hu,
        _,k.mem.mpr hv,issue30_pack_image k pack⟩
    · rintro ⟨n,hn,t,ht,s,hs,u,hu,v,hv,pack⟩
      obtain ⟨i,iw,rfl⟩ := (k.full w n).mp hn
      obtain ⟨r,rs,rfl⟩ := (k.full S t).mp ht
      obtain ⟨q,qs,rfl⟩ := (k.full S s).mp hs
      obtain ⟨j,jl,rfl⟩ := (k.full L u).mp hu
      obtain ⟨l,ll,rfl⟩ := (k.full L v).mp hv
      obtain ⟨x,px⟩ := issue30_pack Z i r q j l
      have eq := issue30_pack_image k px
      obtain ⟨z₁,v₁,u₁,c₁,c₂,c₃,c₄⟩ := eq
      obtain ⟨z₂,v₂,u₂,b₁,b₂,b₃,b₄⟩ := pack
      obtain rfl := kpair_unique_l N ZN.1 c₄ b₄
      obtain rfl := kpair_unique_l N ZN.1 c₃ b₃
      obtain rfl := kpair_unique_l N ZN.1 c₂ b₂
      have same := kpair_unique_l N ZN.1 c₁ b₁
      exact same ▸ k.mem.mpr ((pool x).mpr ⟨i,iw,r,rs,q,qs,j,jl,l,ll,px⟩)
  · intro x hx y hy step
    obtain ⟨u,ux,rfl⟩ := (k.full X x).mp hx
    obtain ⟨v,vx,rfl⟩ := (k.full X y).mp hy
    exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp
      (relation _ ux _ vx (issue30_bad_step_pull Z ZN k step))


/-- DC is used only for this conversion of the old no-stream test;
it is not needed in the target of issue30_blocked_image. -/
theorem issue30_blocked_of_no_stream {w S L a b d : M.Domain}
    (dc : Dc_d I w)
    (none : ∀ X, Issue30Pool (M:=M) w S L X → ∀ f, Structure.IsSetFunctionFromTo I f w X →
      ¬ (∀ i j x y, M.SuccessorOf j i → Entry_d M i x f → Entry_d M j y f →
          Issue30BadStep (M:=M) a b d x y)) :
    Issue30Blocked (M:=M) w S L a b d := by
  obtain ⟨X,pool⟩ := issue30_pool Z w S L
  obtainₛ R, _rel, read := ⟪y, x ∈ X | Issue30BadStep(a,b,d,x,y)⟫ using I
  refine ⟨X,R,pool,fun x hx y hy step => (read y x).mpr ⟨hy,hx,step⟩,?_⟩
  intro Q sub ne
  apply Classical.byContradiction
  intro fail
  obtain ⟨q,hq⟩ := ne
  obtainₛ T, _rel', tr := ⟪x, y ∈ Q | entry_sat_l(y,x,R)⟫ using I
  have serial x (hx : M.mem x Q) : ∃ y, M.mem y Q ∧ Entry_d M x y T := by
    apply Classical.byContradiction
    intro dead
    exact fail ⟨x,hx,fun y hy edge => dead ⟨y,hy,(tr x y).mpr ⟨hx,hy,edge⟩⟩⟩
  obtain ⟨f,fn,_,step⟩ := dc Q T q hq serial
  have fX : Structure.IsSetFunctionFromTo I f w X := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hi
    obtain ⟨v,vq,a'⟩ := fn.2.2 i hi
    exact ⟨v,sub v vq,a'⟩
  apply none X pool f fX
  intro i j x y succ ix jy
  exact ((read y x).mp ((tr x y).mp (step i j x y succ ix jy)).2.2).2.2

#print axioms issue30_bad_step_pull
#print axioms issue30_blocked_image
#print axioms issue30_blocked_of_no_stream
end UltimateL.Intro.WeakCollapse
