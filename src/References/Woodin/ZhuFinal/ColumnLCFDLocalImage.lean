import ColumnLCFDSelectorGraph
import ColumnVpHODRankInputs
import UBBooleanSplitImage
import UBRelativeSectionReaderImage

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
open YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Even target construction commutes with the actual full inclusion of the
local HOD, despite the local reals not being all ambient reals. -/
theorem even_target_image {w R Q A : N.Domain} {Rbig : M.Domain}
    (real : Baire_d J w R) (upper : Baire_d I (e.map w) Rbig)
    (realImg : ∀x,N.mem x R→M.mem (e.map x) Rbig)
    (sub : N.MemberSubset Q R) (a : EvenTarget W w R Q A) :
    EvenTarget Z (e.map w) (e.map R) (e.map Q) (e.map A) := by
  intro r
  constructor
  · intro rA
    obtain ⟨r',r'A,rfl⟩ := (e.full A r).mp rA
    obtain ⟨rr,x,xq,y,yr,split⟩ := (a r').mp r'A
    exact ⟨e.mem.mpr rr,e.map x,e.mem.mpr xq,e.map y,e.mem.mpr yr,
      bool_split_up W Z e real upper realImg rr (sub x xq) yr split⟩
  · rintro ⟨rr,x,xq,y,yr,split⟩
    obtain ⟨r',r'R,rfl⟩ := (e.full R r).mp rr
    obtain ⟨x',x'Q,rfl⟩ := (e.full Q x).mp xq
    obtain ⟨y',y'R,rfl⟩ := (e.full R y).mp yr
    obtain ⟨u,v,ur,vr,localSplit⟩ := bool_split_decode W real r'R
    have upperSplit := bool_split_up W Z e real upper realImg r'R ur vr localSplit
    obtain ⟨eu,ev⟩ := gh_split_eq Z upper.1 upperSplit split
    have xu := e.inj eu
    have yv := e.inj ev
    subst u
    subst v
    exact e.mem.mpr ((a r').mpr ⟨r'R,x',x'Q,y',y'R,localSplit⟩)

/-- Full transfer of the canonical selector graph. Membership pulls from
actual internal functions and the actual real domain, not external choice. -/
theorem selector_graph_image {w R F τ L G V : N.Domain}
    (real : Baire_d J w R) (_ff : N.IsSetFunctionFromTo J F R V)
    (lf : N.IsSetFunctionFromTo J L w w)
    (gr : SelectorGraph W w R F τ L G) :
    SelectorGraph Z (e.map w) (e.map R) (e.map F) (e.map τ) (e.map L) (e.map G) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  -- preserve the relation itself by fullness and preservation of ordered pairs
  have upRel : M.IsSetRelation I (e.map G) := by
    intro p pg
    obtain ⟨q,qg,rfl⟩ := (e.full G p).mp pg
    obtain ⟨a,b,qp⟩ := gr.1 q qg
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full qp⟩
  refine ⟨upRel,?_⟩
  intro y x
  constructor
  · intro hit
    obtain ⟨y',x',h,rfl,rfl⟩ := vp_entry_pull Z W e hit
    obtain ⟨yr,σ,u,ys,ur,l,r,c⟩ := (gr.2 y' x').mp h
    have uf := fn0_of_function_l (ZF.modelsKP W) ((real.2 u).mp ur)
    exact ⟨e.mem.mpr yr,e.map σ,e.map u,(ent ..).mp ys,e.mem.mpr ur,
      (actual_follows_absolute Z W e true real.1 uf).mp l,
      (actual_follows_absolute Z W e false real.1 uf).mp r,
      (reader_re_image Z W e lf (fn0_function_l (ZF.modelsKP W) uf)).mp c⟩
  · rintro ⟨yr,σ,u,ys,ur,l,r,c⟩
    obtain ⟨y',yr',rfl⟩ := (e.full R y).mp yr
    obtain ⟨u',ur',rfl⟩ := (e.full R u).mp ur
    obtain ⟨a,σ',ys',eq,rfl⟩ := vp_entry_pull Z W e ys
    have ea : a=y' := e.inj eq
    subst a
    have uf := (real.2 u').mp ur'
    obtain ⟨x',_,c'⟩ := re_exists_l J W lf uf
    have upc := (reader_re_image Z W e lf uf).mp c'
    have ex : e.map x'=x := re_unique_l I Z.1 upc c
    rw [←ex]
    exact (ent ..).mp ((gr.2 y' x').mpr ⟨yr',σ',u',ys',ur',
      (actual_follows_absolute Z W e true real.1 (fn0_of_function_l (ZF.modelsKP W) uf)).mpr l,
      (actual_follows_absolute Z W e false real.1 (fn0_of_function_l (ZF.modelsKP W) uf)).mpr r,c'⟩)

#print axioms even_target_image
#print axioms selector_graph_image
end UltimateL.RouteCol.LCFD
