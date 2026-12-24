import UltimateL_WoodinGHWoodinWideAbsolute

/-! The join constructed in an inner model acts as a join on *all* outer
reals, including ones not in the inner model.  This is the closure required
by Woodin 1.63: the sample on which the local quotient is computed need
not consist of reals of the local HOD.  No elementarity or absoluteness
for existential assertions about arbitrary reals is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {w κ A S z H E : N.Domain}
variable (hw : N.IsOmega w) (hw' : M.IsOmega (e.map w))
variable (fs : Fseq_space_d J w κ A) (empty : ∀ a, ¬ N.mem a z)
variable (fam : GhWideBfam J w κ A S H)

include fs fam in
private theorem shifted_up {t s n f : N.Domain} (h : Bshift_d J z H t s n f) :
    Bshift_d I (e.map z) (e.map H) (e.map t) (e.map s) (e.map n) (e.map f) := by
  obtain ⟨i,T,R,hc,st,cons⟩ := h
  have ht := (gh_wide_bsub_valid_l J fam hc).2.tree.1 s st
  obtain ⟨_,_,fn⟩ := (fs s).mp ht
  obtain ⟨c,ic,pack⟩ := hc
  exact ⟨e.map i,e.map T,e.map R,⟨e.map c,(image_entry_iff_l e.map e.inj e.full
      (KP.exists_pair (ZF.modelsKP W)) Z.1 i c H).mp ic,gh_wide_pack_up Z W e pack⟩,
    e.mem.mpr st,image_cons_l W Z e.map e.inj e.full fn.1.1 cons⟩

include hw fs empty fam in
private theorem shifted_pull {t s n f : M.Domain} (h : Bshift_d I (e.map z) (e.map H) t s n f) :
    ∃ t₀ s₀ n₀ f₀ : N.Domain, Bshift_d J z H t₀ s₀ n₀ f₀ ∧
      e.map t₀ = t ∧ e.map s₀ = s ∧ e.map n₀ = n ∧ e.map f₀ = f := by
  obtain ⟨i,T,R,⟨c,ic,pc⟩,st,hcons⟩ := h
  obtain ⟨i₀,c₀,ic₀,rfl,rfl⟩ :=
    image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ic
  obtain ⟨t₁,r₁,n₀,f₀,pack,rfl,rfl,rfl,rfl⟩ := gh_wide_pack_pull Z W e pc
  obtain ⟨s₀,st₀,rfl⟩ := (e.full t₁ s).mp st
  have part : Bsub_d J H i₀ t₁ r₁ n₀ f₀ := ⟨c₀,ic₀,pack⟩
  obtain ⟨ik,vt⟩ := gh_wide_bsub_valid_l J fam part
  obtain ⟨l,lw,fn⟩ := (fs s₀).mp (vt.tree.1 s₀ st₀)
  obtain ⟨_,t₀,_,_,_,cons⟩ := cons_exists_l J W hw empty ik lw fn
  exact ⟨t₀,s₀,n₀,f₀,⟨i₀,t₁,r₁,part,st₀,cons⟩,
    cons_unique_l I Z.1 (image_cons_l W Z e.map e.inj e.full fn.1.1 cons) hcons,rfl,rfl,rfl⟩

include hw hw' fs empty fam in
set_option maxHeartbeats 2400000 in
theorem gh_wide_graft_up {T R L B : N.Domain} (g : Bgraft_d J w z H E T R L B)
    (tree : Btree_d J w A S T R L B) :
    Bgraft_d I (e.map w) (e.map z) (e.map H) (e.map E)
      (e.map T) (e.map R) (e.map L) (e.map B) := by
  have tree' := gh_wide_btree_up Z W e hw hw' fs tree
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨?_,tree'.edges,?_,tree'.leaf_fn.1,?_⟩
  · intro t
    constructor
    · intro mt
      obtain ⟨u,ut,rfl⟩ := (e.full T t).mp mt
      rcases (g.nodes u).mp ut with eq | ⟨s,n,f,h⟩
      · exact Or.inl (congrArg e.map eq)
      · exact Or.inr ⟨_,_,_,shifted_up Z W e fs fam h⟩
    · rintro (rfl | ⟨s,n,f,h⟩)
      · exact e.mem.mpr ((g.nodes z).mpr (.inl rfl))
      · obtain ⟨u,v,n₀,f₀,hs,rfl,_,_,_⟩ := shifted_pull Z W e hw fs empty fam h
        exact e.mem.mpr ((g.nodes u).mpr (.inr ⟨v,n₀,f₀,hs⟩))
  · intro t
    constructor
    · intro mt
      obtain ⟨u,ut,rfl⟩ := (e.full L t).mp mt
      rcases (g.negs u).mp ut with ⟨eq,ye⟩ | ⟨s,n,f,h,yes⟩
      · exact .inl ⟨congrArg e.map eq,e.mem.mpr ye⟩
      · exact .inr ⟨_,_,_,shifted_up Z W e fs fam h,e.mem.mpr yes⟩
    · rintro (⟨rfl,ye⟩ | ⟨s,n,f,h,yes⟩)
      · exact e.mem.mpr ((g.negs z).mpr (.inl ⟨rfl,e.mem.mp ye⟩))
      · obtain ⟨u,v,n₀,f₀,hs,rfl,rfl,rfl,rfl⟩ := shifted_pull Z W e hw fs empty fam h
        exact e.mem.mpr ((g.negs u).mpr (.inr ⟨v,n₀,f₀,hs,e.mem.mp yes⟩))
  · intro t b
    constructor
    · intro hit
      obtain ⟨u,v,uv,rfl,rfl⟩ :=
        image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full hit
      obtain ⟨s,n,f,h,hv⟩ := (g.labels u v).mp uv
      exact ⟨_,_,_,shifted_up Z W e fs fam h,(ent s v f).mp hv⟩
    · rintro ⟨s,n,f,h,hv⟩
      obtain ⟨u,v,n₀,f₀,hs,rfl,rfl,rfl,rfl⟩ := shifted_pull Z W e hw fs empty fam h
      obtain ⟨v',b₀,entry,eq,rfl⟩ :=
        image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full hv
      have veq := e.inj eq
      subst v'
      exact (ent u b₀ B).mp ((g.labels u b₀).mpr ⟨v,n₀,f₀,hs,entry⟩)

include hw hw' empty in
/-- A representative actually in the inner model for a signed join.  Its
truth is the indicated Boolean truth on arbitrary outer inputs. -/
theorem gh_wide_inner_join_all_reals (zw : N.mem z w)
    (hf : N.IsSetFunction J H)
    (family : ∀ i c, Rd_entry_d i c H → N.IsOrdinal i ∧ GhWideCode W w S c)
    (side : N.mem z E → ∃ i c, Rd_entry_d i c H ∧ ∀ j d, Rd_entry_d j d H → j=i) :
    ∃ c : N.Domain, Bjoin_d J w z H E c ∧ GhWideCode W w S c ∧ ∀ x : M.Domain,
      GhWideCodeRead Z (e.map w) (e.map S) (e.map c) x ↔
        (N.mem z E ∧ ¬∃ i d : N.Domain, Rd_entry_d i d H ∧
          GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x) ∨
        (¬N.mem z E ∧ ∃ i d : N.Domain, Rd_entry_d i d H ∧
          GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x) := by
  obtain ⟨κ,A,o,fs,fam⟩ := gh_wide_family_alphabet W hw hf family
  obtain ⟨c,join,code,_⟩ := gh_wide_bjoin_exists_l J W hw fs empty zw fam side
  obtain ⟨T,R,L,B,g,pack⟩ := join
  obtain ⟨T',R',L',B',pack',tree⟩ := code
  obtain ⟨rfl,rfl,rfl,rfl⟩ := bpack_unique_l J pack pack'
  have graft := gh_wide_graft_up Z W e hw hw' fs empty fam g tree
  have tree' := gh_wide_btree_up Z W e hw hw' fs tree
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have ord' := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp o
  have pack' := gh_wide_pack_up Z W e pack
  have code' : Bcode_d I (e.map w) (e.map A) (e.map S) (e.map c) := ⟨_,_,_,_,pack',tree'⟩
  have outerFam : GhWideBfam I (e.map w) (e.map κ) (e.map A) (e.map S) (e.map H) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ah
      obtain ⟨b,bh,rfl⟩ := (e.full H a).mp ah
      obtain ⟨i,d,pair⟩ := hf.1 b bh
      exact ⟨_,_,image_kpair_l e.map e.full pair⟩
    · intro i d b id ib
      obtain ⟨i₀,d₀,id₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full id
      obtain ⟨i',b₀,ib₀,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ib
      have ieq := e.inj eq
      subst i'
      exact congrArg e.map (hf.2 i₀ d₀ b₀ id₀ ib₀)
    · intro i d id
      obtain ⟨i₀,d₀,id₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full id
      obtain ⟨ik,t,r,l,b,p,v⟩ := fam.2 i₀ d₀ id₀
      exact ⟨e.mem.mpr ik,_,_,_,_,gh_wide_pack_up Z W e p,gh_wide_btree_up Z W e hw hw' fs v⟩
  have empty' (a) : ¬ M.mem a (e.map z) := fun az =>
    ((e.full z a).mp az).elim fun t h => empty t h.1
  refine ⟨c,⟨_,_,_,_,g,pack⟩,⟨κ,A,o,fs,_,_,_,_,pack,tree⟩,fun x => ?_⟩
  obtain ⟨D,ev,_⟩ := bsem_exists_unique_l I Z tree'.wf _ _ x
  have v := gh_wide_bgraft_value_l I Z hw' fs' empty' (e.mem.mpr zw) outerFam graft ev
  have raw := (gh_wide_code_read_iff Z code' ⟨_,_,ord',fs',code'⟩).trans
    ((bsat_root_l I Z pack' tree' ev empty').trans v)
  have agreement : (∃ i d, Rd_entry_d i d (e.map H) ∧
        Bsat_d I (e.map w) (e.map A) (e.map S) d x) ↔
      ∃ i d : N.Domain, Rd_entry_d i d H ∧ GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x := by
    constructor
    · rintro ⟨i,d,id,yes⟩
      obtain ⟨i₀,d₀,id₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full id
      exact ⟨i₀,d₀,id₀,_,_,ord',fs',yes⟩
    · rintro ⟨i,d,id,yes⟩
      have id' := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i d H).mp id
      have bc := (outerFam.2 _ _ id').2
      exact ⟨_,_,id',(gh_wide_code_read_iff Z bc ⟨_,_,ord',fs',bc⟩).mp yes⟩
  exact raw.trans (or_congr (and_congr e.mem (not_congr agreement))
    (and_congr (not_congr e.mem) agreement))

#print axioms gh_wide_graft_up
#print axioms gh_wide_inner_join_all_reals
end UltimateL.Intro.RankMarker
