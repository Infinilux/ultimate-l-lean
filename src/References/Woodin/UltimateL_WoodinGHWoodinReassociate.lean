import UltimateL_WoodinGHWoodinNamePairTruth
import UltimateL_WoodinGHPairMap

/-! The canonical change of the parentheses on three Baire reals is a
total, single-valued, set-language operation in every ZF inner model.
The operation commutes with every full transitive embedding. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

set_predicate GhReassociate / ghReassociate_m (w f g t u) in M using Z.1 :=
  ⟪∃ x y z h k, Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧ Fn0_d(w,w,z) ∧
    GhCodePair(w,f,g,x,y,h) ∧ GhCodePair(w,f,g,h,z,t) ∧ GhCodePair(w,f,g,y,z,k) ∧ GhCodePair(w,f,g,x,k,u)⟫

theorem gh_reassociate_unique {w f g t u v : M.Domain} (idx : Kc_index_d J w f g)
    (hu : GhReassociate w f g t u) (hv : GhReassociate w f g t v) : u=v := by
  obtain ⟨x,y,z,h,k,xf,yf,zf,xy,ht,yz,xk⟩ := hu
  obtain ⟨a,b,c,i,j,af,bf,cf,ab,it,bc,aj⟩ := hv
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx xy.1 zf ab.1 cf ht it
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx xf yf af bf xy ab
  obtain rfl := gh_pair_unique Z idx yf zf yz bc
  exact gh_pair_unique Z idx xf yz.1 xk aj

theorem gh_reassociate_exists {w f g t : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (tf : Fn0_d w w t) : ∃ u, GhReassociate w f g t u := by
  obtain ⟨h,z,hf,zf,hz⟩ := gh_unpair_real Z idx tf
  obtain ⟨x,y,xf,yf,xy⟩ := gh_unpair_real Z idx hf
  obtain ⟨k,yz⟩ := gh_codePair_exists Z hw idx yf zf
  obtain ⟨u,xk⟩ := gh_codePair_exists Z hw idx xf yz.1
  exact ⟨u,x,y,z,h,k,xf,yf,zf,xy,hz,yz,xk⟩

include Z V in
theorem gh_reassociate_image (e : FullMap N M) {w f g t u : N.Domain} (h : GhReassociate w f g t u) :
    GhReassociate (e.map w) (e.map f) (e.map g) (e.map t) (e.map u) := by
  obtain ⟨x,y,z,a,b,xf,yf,zf,xy,az,yz,xb⟩ := h
  have im s := rq_fn_image_l V Z e.map e.inj e.full w w s
  exact ⟨e.map x,e.map y,e.map z,e.map a,e.map b,(im x).mp xf,(im y).mp yf,(im z).mp zf,
    gh_code_pair_image V Z e xy,gh_code_pair_image V Z e az,gh_code_pair_image V Z e yz,gh_code_pair_image V Z e xb⟩

set_predicate GhReassocMarked / ghReassocMarked_m (Y w S C f g c) in M using Z,Z.1,K,J :=
  ⟪∃ t u, GhPrefixDecode(S,C,Y,t) ∧ GhReassociate(w,f,g,t,u) ∧ GhWideCodeRead(w,S,c,u)⟫

noncomputable def ghReassocFormula : Formula 1 7 :=
  ghReassocMarked_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem gh_reassoc_closed : ghReassocFormula.FreeClosed :=
  ghReassocMarked_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

theorem gh_reassoc_reads (ρ : Env M 7) : Formula.satisfies ρ ghReassocFormula ↔
    GhReassocMarked Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) :=
  ghReassocMarked_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem gh_reassoc_full_read (e : FullMap N M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {Y w S C f g c : N.Domain} (hw : N.IsOmega w) (idx : Kc_index_d J (e.map w) (e.map f) (e.map g))
    {t u : M.Domain} (tf : Fn0_d (e.map w) (e.map w) t) (rel : GhReassociate (e.map w) (e.map f) (e.map g) t u)
    (dec : GhPrefixDecode (e.map S) (e.map C) (e.map Y) t) :
    GhReassocMarked V Y w S C f g c ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) u := by
  have cmp {t' u' : N.Domain} (ht : GhPrefixDecode S C Y t') (hu : GhReassociate w f g t' u') : e.map u'=u := by
    have te := gh_prefix_decode_unique Z (gh_prefix_decode_image Z V e ht) dec
    have rr := gh_reassociate_image Z V e hu
    exact gh_reassociate_unique Z idx (te ▸ rr) rel
  constructor
  · rintro ⟨t',u',ht,hu,h⟩
    exact cmp ht hu ▸ (gh_read_on_full_image Z V e ord hw).mp h
  · intro read
    obtain ⟨t',ht⟩ := gh_prefix_decode_exists V S C Y
    have te := gh_prefix_decode_unique Z (gh_prefix_decode_image Z V e ht) dec
    obtain ⟨f',g',ind⟩ := kc_index_exists_l V hw
    have eq := WoodinProduct.Hod.pair_parameters_unique Z (ind.image_l V Z e.map e.inj e.full hw) idx
    obtain rfl : f'=f := e.inj eq.1
    obtain rfl : g'=g := e.inj eq.2
    obtain ⟨u',hu⟩ := gh_reassociate_exists V hw ind
      ((rq_fn_image_l V Z e.map e.inj e.full ..).mpr (show Fn0_d (e.map w) (e.map w) (e.map t') from te.symm ▸ tf))
    exact ⟨t',u',ht,hu,(gh_read_on_full_image Z V e ord hw).mpr
      (show GhWideCodeRead Z (e.map w) (e.map S) (e.map c) (e.map u') by rw [cmp ht hu]; exact read)⟩

#print axioms gh_reassociate_image
#print axioms gh_reassoc_full_read
end UltimateL.Intro.RankMarker
