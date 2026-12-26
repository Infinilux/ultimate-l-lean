import UltimateL_WoodinGHWoodinWideLeafSubstitution
import UltimateL_WoodinGHWoodinWideAbsolute

/-! The literal leaf-graft construction is absolute for full maps.
The actual inner output code therefore has its intended evaluation
on outer reals, which is essential for the finite-real extensions of
a strongly ∞-Borel closed ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem gh_wide_subst_image (e : FullMap N M) {w κ A S E C c d : N.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e.map w))
    (space : Fseq_space_d J w κ A) (he : N.IsSetInjectionFromTo J E S κ)
    (code : Bcode_d J w A S c) (sub : GhWideSubst J w A S E C c d) :
    GhWideSubst I (e.map w) (e.map A) (e.map S) (e.map E) (e.map C) (e.map c) (e.map d) := by
  obtain ⟨T,R,L,B,U,Q,G,hp,hq,h⟩ := sub
  obtain ⟨t,r,l,b,hp',tree⟩ := code
  obtain ⟨et,er,el,eb⟩ := bpack_unique_l J hp' hp
  subst t r l b
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  have tag (b s : N.Domain) : GhWideLeafTag J w A S E C B b s ↔
      GhWideLeafTag I (e.map w) (e.map A) (e.map S) (e.map E) (e.map C) (e.map B) (e.map b) (e.map s) := by
    constructor
    · rintro ⟨ba,ss,a,t,i,atEdge,si,ts,ab⟩
      have aA := tree.tree.1 a (tree.leaf a t atEdge).1
      refine ⟨e.mem.mpr ba,e.mem.mpr ss,e.map a,e.map t,e.map i,
        (ent a t B).mp atEdge,(ent s i E).mp si,(ent t s C).mp ts,?_⟩
      exact (image_end_l W Z e.map e.inj e.full hw hw' space ba aA).mp ab
    · rintro ⟨ba,ss,a,t,i,atEdge,si,ts,ab⟩
      obtain ⟨a',t',atEdge',rfl,rfl⟩ := pull atEdge
      obtain ⟨s',i',si',eq,rfl⟩ := pull si
      have es : s' = s := e.inj eq
      subst s'
      have aA := tree.tree.1 a' (tree.leaf a' t' atEdge').1
      exact ⟨e.mem.mp ba,e.mem.mp ss,a',t',i',atEdge',si',(ent t' s C).mpr ts,
        (image_end_l W Z e.map e.inj e.full hw hw' space (e.mem.mp ba) aA).mpr ab⟩
  have tagOld {b s : M.Domain}
      (hs : GhWideLeafTag I (e.map w) (e.map A) (e.map S) (e.map E) (e.map C) (e.map B) b s) :
      ∃ a t, GhWideLeafTag J w A S E C B a t ∧ e.map a = b ∧ e.map t = s := by
    obtain ⟨a,_,rfl⟩ := (e.full A b).mp hs.1
    obtain ⟨t,_,rfl⟩ := (e.full S s).mp hs.2.1
    exact ⟨a,t,(tag a t).mpr hs,rfl,rfl⟩
  have ext := gh_wide_leaf_ext_blext J W.1 he h
  have new := gh_wide_blext_valid_l J W hw space tree ext
  have new' := gh_wide_btree_up Z W e hw hw' space new
  have ext' : GhWideLeafExt I (e.map w) (e.map A) (e.map S) (e.map E) (e.map C)
      (e.map T) (e.map B) (e.map U) (e.map Q) (e.map G) := by
    refine ⟨?_,new'.edges,?_,?_⟩
    · intro p
      constructor
      · intro pu
        obtain ⟨a,au,rfl⟩ := (e.full U p).mp pu
        rcases (h.1 a).mp au with atEdge' | ⟨s,as'⟩
        · exact .inl (e.mem.mpr atEdge')
        · exact .inr ⟨e.map s,(tag a s).mp as'⟩
      · rintro (pt | ⟨s,hs⟩)
        · obtain ⟨a,atEdge,rfl⟩ := (e.full T p).mp pt
          exact e.mem.mpr ((h.1 a).mpr (.inl atEdge))
        · obtain ⟨a,t,atEdge,rfl,rfl⟩ := tagOld hs
          exact e.mem.mpr ((h.1 a).mpr (.inr ⟨t,atEdge⟩))
    · intro p pg
      obtain ⟨q,qg,rfl⟩ := (e.full G p).mp pg
      obtain ⟨a,b,ab⟩ := h.2.2.1 q qg
      exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
    · intro a s
      constructor
      · intro as'
        obtain ⟨b,t,bt,rfl,rfl⟩ := pull as'
        exact (tag b t).mp ((h.2.2.2 b t).mp bt)
      · intro as'
        obtain ⟨b,t,bt,rfl,rfl⟩ := tagOld as'
        exact (ent b t G).mp ((h.2.2.2 b t).mpr bt)
  exact ⟨e.map T,e.map R,e.map L,e.map B,e.map U,e.map Q,e.map G,
     gh_wide_pack_up Z W e hp,gh_wide_pack_up Z W e hq,ext'⟩

#print axioms gh_wide_subst_image
end UltimateL.Intro.RankMarker
