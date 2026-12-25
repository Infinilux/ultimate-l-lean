import UltimateL_Woodin44TraceScaleEligible
import UltimateL_Woodin44FixedTagBuild
/-! Genuine branch pullback for the norm compiler. A finite prefix
of a GhNormTree branch is witnessed by *one* positive anchor; it
need not be the same anchor at different lengths. Per-coordinate
inverse uniqueness glues these into an old branch, inside D. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles UltimateL.Woodin44.TaggedSource
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate AnchorDigit / anchorDigit_m (E V V' i c d) in M :=
  ⟪∃ x ∈ E, ∃ q q', rd_entry0_sat_l(x,q,V) ∧ rd_entry0_sat_l(x,q',V') ∧
    rd_entry0_sat_l(i,c,q) ∧ rd_entry0_sat_l(i,d,q')⟫

structure AnchorWords (w R E Q S V : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I V E S
  typ : ∀ x q, Rd_entry_d x q V → M.IsSetFunctionFromTo I q w Q
  left : ∀ x q, Rd_entry_d x q V → M.IsLeftFunctionProjection I x q w w
  real : M.MemberSubset E R

private theorem anchor_push {r p i c : M.Domain} (h : M.MemberSubset r p) (ic : Rd_entry_d i c r) :
    Rd_entry_d i c p := ic.elim fun u hu => ⟨u,hu.1,h u hu.2⟩

private theorem anchor_prefix {w Q F E S V T x p k : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F) (fn : M.IsSetFunctionFromTo I V E S)
    (tree : GhNormTree (M:=M) F V T) (path : GhChartBranch Z w Q F T x p)
    (kw : M.mem k w) : ∃ h u q, M.IsRestrictionOf I h p k ∧
      M.mem u E ∧ Rd_entry_d u q V ∧ M.MemberSubset h q := by
  obtain ⟨h,hf,res,_⟩ := ds_prefix_l I Z hw path.1 kw
  have hp := (ds_restrict_iff_l I hf path.1.1).mp res
  obtain ⟨_,u,q,uq,hq⟩ := (tree h).mp (path.2.1 h ((fs h).mpr ⟨k,kw,hf⟩) hp)
  exact ⟨h,u,q,res,fn.input_mem_of_pairMember uq,uq,hq⟩

/-- The actual paired words of every new branch pull back to old
paired words. In particular the first real coordinate is exactly
the original real, even on branches not themselves anchors. -/
theorem normalized_branch_pulls_back {w R E Q Q' F F' S S' V V' T T' x p' : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F) (fs' : Fseq_space_d I w Q' F')
    (old : AnchorWords Z w R E Q S V) (new : AnchorWords Z w R E Q' S' V')
    (tree : GhNormTree (M:=M) F' V' T') (legit : ∀ u q, Rd_entry_d u q V → Branch_d F T q)
    (inverse : ∀ i c b d, AnchorDigit E V V' i c d → AnchorDigit E V V' i b d → c=b)
    (path : GhChartBranch Z w Q' F' T' x p') :
    ∃ p, GhChartBranch Z w Q F T x p ∧
      ∀ i c d, Rd_entry_d i c p → Rd_entry_d i d p' → AnchorDigit E V V' i c d := by
  obtainₛ (point) p,pf,read := ⟪i ∈ w ↦ c ∈ Q | ∃ d ∈ Q', rd_entry0_sat_l(i,d,p') ∧ AnchorDigit(E,V,V',i,c,d)⟫ using I
  case value =>
    intro i iw
    obtain ⟨l,ls,lw⟩ := hw.1.2 i iw
    obtain ⟨h,u,q',res,uE,uq',hq⟩ := anchor_prefix Z hw fs' new.fn tree path lw
    obtain ⟨d,dQ,id⟩ := path.1.2.2 i iw
    have iq' := anchor_push hq ((res.2 i d).mpr ⟨ls.predecessor_mem,id⟩)
    obtain ⟨q,_,uq⟩ := old.fn.2.2 u uE
    obtain ⟨c,cQ,ic⟩ := (old.typ _ _ uq).2.2 i iw
    have key : AnchorDigit E V V' i c d := ⟨u,uE,q,q',uq,uq',ic,iq'⟩
    refine ⟨c,cQ,⟨d,dQ,id,key⟩,?_⟩
    rintro b ⟨d',_,id',ib⟩
    obtain rfl := path.1.1.2 i d d' id id'
    exact inverse i c b d key ib
  have pairs {i c d} (ic : Rd_entry_d i c p) (id : Rd_entry_d i d p') :
      AnchorDigit E V V' i c d := by
    obtain ⟨_,t,_,it,hit⟩ := (read i c).mp ic
    exact path.1.1.2 i t d it id ▸ hit
  have sameReal {i c d a h} (key : AnchorDigit E V V' i c d) (ca : KPair_d M c a h) :
      ∃ k, KPair_d M d a k := by
    obtain ⟨u,_,q,q',uq,uq',ic,id⟩ := key
    have ux := ((old.left _ _ uq).2 i a).mpr ⟨c,h,ic,ca⟩
    obtain ⟨d',k,id',pr⟩ := ((new.left _ _ uq').2 i a).mp ux
    exact ⟨k,(new.typ _ _ uq').1.2 i d' d id' id ▸ pr⟩
  refine ⟨p,⟨pf,?_,?_,?_⟩,fun _ _ _ => pairs⟩
  · intro t tF tp
    obtain ⟨k,kw,tf⟩ := (fs t).mp tF
    obtain ⟨h,u,q',res,uE,uq',hq⟩ := anchor_prefix Z hw fs' new.fn tree path kw
    obtain ⟨q,_,uq⟩ := old.fn.2.2 u uE
    apply legit u q uq t tF
    intro v vt
    obtain ⟨i,c,vpc⟩ := tf.1.1 v vt
    have ic : Rd_entry_d i c t := ⟨v,vpc,vt⟩
    have ik := tf.input_mem_of_pairMember ic
    have iw := (hw.isOrdinal K).transitive k kw i ik
    obtain ⟨d,_,id⟩ := path.1.2.2 i iw
    obtain ⟨b,_,ib⟩ := (old.typ _ _ uq).2.2 i iw
    have same : c=b := inverse i c b d (pairs (anchor_push tp ic) id)
      ⟨u,uE,q,q',uq,uq',ib,anchor_push hq ((res.2 i d).mpr ⟨ik,id⟩)⟩
    obtain ⟨v',v'pc,v'q⟩ := same.symm ▸ ib
    exact (I.unique v'pc vpc) ▸ v'q
  · exact path.2.2.1
  · intro i a
    constructor
    · intro ix
      obtain ⟨d,k,id,dk⟩ := (path.2.2.2 i a).mp ix
      obtain ⟨c,_,ic⟩ := pf.2.2 i (path.1.input_mem_of_pairMember id)
      obtain ⟨u,_,q,q',uq,uq',icq,idq⟩ := pairs ic id
      have ua := ((new.left _ _ uq').2 i a).mpr ⟨d,k,idq,dk⟩
      obtain ⟨c',l,ic',cl⟩ := ((old.left _ _ uq).2 i a).mp ua
      exact ⟨c,l,ic,(old.typ _ _ uq).1.2 i c' c ic' icq ▸ cl⟩
    · rintro ⟨c,k,ic,ck⟩
      obtain ⟨d,_,id⟩ := path.1.2.2 i (pf.input_mem_of_pairMember ic)
      obtain ⟨l,dl⟩ := sameReal (pairs ic id) ck
      exact (path.2.2.2 i a).mpr ⟨d,l,id,dl⟩

#print axioms normalized_branch_pulls_back
end UltimateL.Intro.RankMarker