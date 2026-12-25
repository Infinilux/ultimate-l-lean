import UltimateL_WoodinIssue30Seek
/-!
# Issue 30: a marked witness precludes the old rank obstruction

DC is used only to get an old rank in the absence of an old
stream. A new true witness rules out that rank via Separation on
all eligible finite cuts, without assuming choice in the target.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Denied / issue30Denied_m (w S L h a b T z) in M using Z.1 :=
  ⟪∃ X R, Issue30Pool(w,S,L,X) ∧
    (∀ x ∈ X, ∀ y ∈ X, Issue30SeekStep(h,a,b,T,z,x,y) → entry_sat_l(y,x,R)) ∧ Wf_rel_d(X,R)⟫

include Z in
theorem issue30_denied_image {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w S L h a b T z : M.Domain}
    (block : Issue30Denied (M:=M) w S L h a b T z) :
    Issue30Denied (M:=N) (k.map w) (k.map S) (k.map L) (k.map h) (k.map a) (k.map b) (k.map T) (k.map z) := by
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
      (relation _ ux _ vx (issue30_seek_step_pull Z ZN k step))


/-- DC is used only for this conversion of the old no-stream test;
it is not needed in the target of issue30_denied_image. -/
theorem issue30_denied_of_no_stream {w S L h a b T z : M.Domain}
    (dc : Dc_d I w)
    (none : ∀ X, Issue30Pool (M:=M) w S L X → ∀ f, Structure.IsSetFunctionFromTo I f w X →
      ¬ (∀ i j x y, M.SuccessorOf j i → Entry_d M i x f → Entry_d M j y f →
          Issue30SeekStep (M:=M) h a b T z x y)) :
    Issue30Denied (M:=M) w S L h a b T z := by
  obtain ⟨X,pool⟩ := issue30_pool Z w S L
  obtainₛ R, _rel, read := ⟪y, x ∈ X | Issue30SeekStep(h,a,b,T,z,x,y)⟫ using I
  refine ⟨X,R,pool,fun x hx y hy step => (read y x).mpr ⟨hy,hx,step⟩,?_⟩
  intro Q sub ne
  apply Classical.byContradiction
  intro fail
  obtain ⟨q,hq⟩ := ne
  obtainₛ Rev, _rel', tr := ⟪x, y ∈ Q | entry_sat_l(y,x,R)⟫ using I
  have serial x (hx : M.mem x Q) : ∃ y, M.mem y Q ∧ Entry_d M x y Rev := by
    apply Classical.byContradiction
    intro dead
    exact fail ⟨x,hx,fun y hy edge => dead ⟨y,hy,(tr x y).mpr ⟨hx,hy,edge⟩⟩⟩
  obtain ⟨f,fn,_,step⟩ := dc Q Rev q hq serial
  have fX : Structure.IsSetFunctionFromTo I f w X := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hi
    obtain ⟨v,vq,a'⟩ := fn.2.2 i hi
    exact ⟨v,sub v vq,a'⟩
  apply none X pool f fX
  intro i j x y succ ix jy
  exact ((read y x).mp ((tr x y).mp (step i j x y succ ix jy)).2.2).2.2


structure Issue30Evidence (w S h a b T z : M.Domain) : Prop where
  exists_chart : ∃ A R F y U V, Issue30Chart Z S w h A R F ∧ Entry_d M a y F ∧
    (∀ i j k, Entry_d M i j y → Entry_d M i k z → j = k) ∧
    Structure.IsSetFunctionFromTo I U w w ∧ Structure.IsSetFunctionFromTo I V w w ∧
    (M.mem b w → Issue30Align (M:=M) w a b R T U V)

set_option maxHeartbeats 1400000 in
theorem issue30_evidence_avoids_denial {w L S h a b T z : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (fh : Structure.IsSetFunctionFromTo I h w w)
    (hit : Issue30Evidence Z w S h a b T z) :
    ¬ Issue30Denied (M:=M) w S L h a b T z := by
  intro block
  obtain ⟨X,E,pool,edges,wf⟩ := block
  obtain ⟨A,R,F,y,U,V,chart,ay,bits,fu,fv,ok⟩ := hit.exists_chart
  obtain ⟨frame,r,_,_,_,nodes⟩ := chart
  obtainₛ Y, read := ⟪x ∈ X | ∃ n ∈ w, ∃ t u v,
    Issue30Pack(x,n,t,t,u,v) ∧ a ∈ n ∧ Issue30Node(h,A,R,F,r,n,t) ∧
    Formula.satisfies_isRestriction_iff(u,U,n) ∧
    Formula.satisfies_isRestriction_iff(v,V,n)⟫ using I
  have avail n (nw : M.mem n w) (an : M.mem a n) :
      ∃ x t u v, M.mem x Y ∧ Issue30Pack (M:=M) x n t t u v ∧
        Issue30Node Z h A R F r n t ∧
        Structure.IsRestrictionOf I u U n ∧ Structure.IsRestrictionOf I v V n := by
    obtain ⟨t,ts,lt⟩ := nodes n nw
    obtain ⟨u,un,cu,_⟩ := ds_prefix_l I Z hw fu nw
    obtain ⟨v,vn,cv,_⟩ := ds_prefix_l I Z hw fv nw
    obtain ⟨x,pack⟩ := issue30_pack Z n t t u v
    have xx := (pool x).mpr ⟨n,nw,t,ts,t,ts,u,(space u).mpr ⟨n,nw,un⟩,
        v,(space v).mpr ⟨n,nw,vn⟩,pack⟩
    exact ⟨x,t,u,v,(read x).mpr ⟨xx,n,nw,t,u,v,pack,an,lt,cu,cv⟩,pack,lt,cu,cv⟩
  obtain ⟨asub,_,typed,_,_,_,ff,df,_⟩ := frame
  have aa := (df a).mpr ⟨y,ay⟩
  have aw := asub a aa
  obtain ⟨m,su,mw⟩ := hw.1.2 a aw
  obtain ⟨x₀,_,_,_,start,_⟩ := avail m mw su.predecessor_mem
  have sub : M.MemberSubset Y X := fun x hx => ((read x).mp hx).1
  obtain ⟨x,hx,terminal⟩ := wf Y sub ⟨x₀,start⟩
  obtain ⟨xx,n,nw,t,u,v,pack,an,lt,cu,cv⟩ := (read x).mp hx
  obtain ⟨l,sl,lw⟩ := hw.1.2 n nw
  have inc : M.MemberSubset n l := fun i ni => (sl i).mpr (.inl ni)
  obtain ⟨x',t',u',v',hx',pack',lt',cu',cv'⟩ := avail l lw (inc a an)
  have et := issue30_nodes_extend Z inc ff lt lt'
  refine terminal x' hx' (edges x xx x' (sub x' hx')
    ⟨n,t,t,u,v,l,t',t',u',v',pack,pack',sl.predecessor_mem,
      issue30_cuts_extend Z inc cu cu',issue30_cuts_extend Z inc cv cv',et,et,?_⟩)
  obtain ⟨c,d,e,p,q,J,W,B,k₁,k₂,k₃,k₄,cp,_,ja,_,wr,_,db,rf⟩ := lt
  have node : Issue30Pack (M:=M) t p q J W B := ⟨c,d,e,k₁,k₂,k₃,k₄⟩
  have sw := hw.transitive (ZF.modelsKP Z) n nw
  have width := issue30_cut_width Z sw fh.2.1 cp
  have aj := (ja a).mpr ⟨an,aa⟩
  obtain ⟨y',ay'⟩ := (db a).mp aj
  obtain ⟨y₀,ay₀,yy⟩ := rf _ _ ay'
  obtain rfl := ff.2 _ _ _ ay ay₀
  refine ⟨an,issue30_cut_width Z sw fu.2.1 cu,issue30_cut_width Z sw fv.2.1 cv,
    ⟨p,q,J,W,B,node,width⟩,p,q,J,W,B,y',node,width,?_,aj,ay',?_,?_⟩
  · intro o op
    obtain ⟨i,j,code,ij⟩ := cp.1.mem_iff_pairMember.mp op
    exact fh.1.1.mem_iff_pairMember.mpr ⟨i,j,code,((cp.2 i j).mp ij).2⟩
  · exact fun i j k ij ik => bits i j k ((yy.2 i j).mp ij).2 ik
  · intro bn
    apply issue30_align_cut Z sw an bn _ (fun _ _ _ _ => Iff.rfl) cu cv (ok (sw b bn))
    intro i ni j nj
    exact (wr i j).trans ⟨fun e => e.2.2,fun ij =>
      ⟨(ja i).mpr ⟨ni,(typed i j ij).1⟩,(ja j).mpr ⟨nj,(typed i j ij).2⟩,ij⟩⟩

#print axioms issue30_denied_image
#print axioms issue30_denied_of_no_stream
#print axioms issue30_evidence_avoids_denial
end UltimateL.Intro.WeakCollapse
