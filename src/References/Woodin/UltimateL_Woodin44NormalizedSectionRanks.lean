import UltimateL_Woodin44NormalizedLeftmost
import UltimateL_Woodin44SectionNameDomain
import UltimateL_Woodin44FixedTagRankSplit

/-! Normalization preserves the actual values of all named negative
section ranks, not only whether a branch exists or whether a rank is finite. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.Woodin44.SectionProfiles UltimateL.Woodin44.TaggedSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem norm_push {s q i a : M.Domain} (sub : M.MemberSubset s q) (h : Rd_entry_d i a s) :
    Rd_entry_d i a q := h.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩

private theorem letters_same_step {w R E κ θ Q Q' U U' B B' x y q p q' p' n m s t s' t' : M.Domain}
    (hw : M.IsOmega w) (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (col : ColumnAgreement (N:=M) E B B') (nw : M.mem n w) (mw : M.mem m w)
    (xq : Rd_entry_d x q B) (xq' : Rd_entry_d x q' B') (yp : Rd_entry_d y p B) (yp' : Rd_entry_d y p' B')
    (sF : Fn0_d n Q s) (sF' : Fn0_d n Q' s') (tF : Fn0_d m Q t) (tF' : Fn0_d m Q' t')
    (sq : M.MemberSubset s q) (tp : M.MemberSubset t p) (sq' : M.MemberSubset s' q') (tp' : M.MemberSubset t' p') :
    Step_d I w s t ↔ Step_d I w s' t' := by
  rw [tree_step_iff_l I Z hw nw mw (fn0_function_l K sF) (fn0_function_l K tF),
    tree_step_iff_l I Z hw nw mw (fn0_function_l K sF') (fn0_function_l K tF')]
  apply and_congr_right
  intro suc
  have nm : M.MemberSubset n m := fun i hi => (suc i).mpr (.inl hi)
  have eqv {i a b c d} (sa : Rd_entry_d i a s) (sb : Rd_entry_d i b s')
      (tc : Rd_entry_d i c t) (td : Rd_entry_d i d t') : a=c ↔ b=d :=
    anchor_letters_agree Z pr pr' old new col
      ⟨x,old.fn.input_mem_of_pairMember xq,q,q',xq,xq',norm_push sq sa,norm_push sq' sb⟩
      ⟨y,old.fn.input_mem_of_pairMember yp,p,p',yp,yp',norm_push tp tc,norm_push tp' td⟩
  constructor
  · intro st v vs
    obtain ⟨i,b,vp⟩ := (fn0_function_l K sF').1.1 v vs
    have sb : Rd_entry_d i b s' := ⟨v,vp,vs⟩
    have ii := (sF'.bound_l sb).1
    obtain ⟨a,_,sa⟩ := sF.2.1 i ii
    obtain ⟨d,_,td⟩ := tF'.2.1 i (nm i ii)
    obtain rfl := (eqv sa sb (norm_push st sa) td).mp rfl
    obtain ⟨v',vp',vt⟩ := td
    exact I.unique vp' vp ▸ vt
  · intro st v vs
    obtain ⟨i,a,vp⟩ := (fn0_function_l K sF).1.1 v vs
    have sa : Rd_entry_d i a s := ⟨v,vp,vs⟩
    have ii := (sF.bound_l sa).1
    obtain ⟨b,_,sb⟩ := sF'.2.1 i ii
    obtain ⟨c,_,tc⟩ := tF.2.1 i (nm i ii)
    obtain rfl := (eqv sa sb tc (norm_push st sb)).mpr rfl
    obtain ⟨v',vp',vt⟩ := tc
    exact I.unique vp' vp ▸ vt

private theorem decode_same_name {w R E κ θ Q Q' F F' T T' K₀ K₁ y a s s' U U' B B' : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (ot : M.IsOrdinal θ)
    (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (least : ∀ x q, Rd_entry_d x q B → GhChartLeftmost Z w Q F T x q)
    (least' : ∀ x q, Rd_entry_d x q B' → GhChartLeftmost Z w Q' F' T' x q)
    (h : SectionNodeName Z w Q F T E K₀ y a s) (h' : SectionNodeName Z w Q' F' T' E K₁ y a s') :
    ∃ n x q q', M.mem n w ∧ Rd_entry_d x q B ∧ Rd_entry_d x q' B' ∧
      Fn0_d n Q s ∧ Fn0_d n Q' s' ∧ M.MemberSubset s q ∧ M.MemberSubset s' q' := by
  obtain ⟨_,n,nw,x,xE,ax,_,b,lb,sf,sb⟩ := h
  obtain ⟨_,m,_,x',_,ax',_,b',lb',sf',sb'⟩ := h'
  obtain ⟨rfl,rfl⟩ := I.injective ax ax'
  obtain ⟨q,_,xq⟩ := old.fn.2.2 x xE
  obtain ⟨q',_,xq'⟩ := new.fn.2.2 x xE
  obtain rfl := gh_chart_leftmost_unique Z hw oκ pr (least _ _ xq) lb
  obtain rfl := gh_chart_leftmost_unique Z hw ot pr' (least' _ _ xq') lb'
  exact ⟨n,x,q,q',nw,xq,xq',sf,sf',sb,sb'⟩

/-- For any actual negative section, ranks on all corresponding names
are literally the same ordinals, before and after native compilation.
The node tables and Wr graphs are not assumed to be in the small
model. The equality uses the single ordinary child relation on all
real names of this y, not an assumed isomorphism of the source trees. -/
theorem normalized_section_rank_eq {w R E κ θ Q Q' F F' T T' K₀ K₁ y H H' U U' B B' : M.Domain}
    (real : Baire_d I w R) (yr : M.mem y R) (oκ : M.IsOrdinal κ) (ot : M.IsOrdinal θ)
    (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (fs : Fseq_space_d I w Q F) (fs' : Fseq_space_d I w Q' F')
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (least : ∀ x q, Rd_entry_d x q B → GhChartLeftmost Z w Q F T x q)
    (src : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ M.mem x E))
    (tree : GhNormTree (M:=M) F' B' T') (col : ColumnAgreement (N:=M) E B B')
    (core : GhActualLeftCore Z w Q F T R E K₀) (core' : GhActualLeftCore Z w Q' F' T' R E K₁)
    (height : SectionHeight Z w Q K₀ y H) (height' : SectionHeight Z w Q' K₁ y H') :
    ∀ a s s' α β, SectionNodeName Z w Q F T E K₀ y a s →
      SectionNodeName Z w Q' F' T' E K₁ y a s' → Rd_entry_d s α H → Rd_entry_d s' β H' → α=β := by
  have least' := fun {x q} => @normalized_anchor_is_leftmost _ Z w R E κ θ Q Q' F F' U U' B B' T T' x q
    real.1 pr pr' fs fs' old new least tree col
  have src' x (xf : Fn0_d w w x) : Tp_projection_d I w w Q' F' T' x ↔ M.mem x E := by
    constructor
    · rintro ⟨p,pb⟩
      obtain ⟨q,hq,_⟩ := normalized_branch_pulls_back Z real.1 fs fs' old new tree
        (fun t b h => (least _ _ h).1.2.1)
        (fun _ _ _ _ g g' => (anchor_letters_agree Z pr pr' old new col g g').mpr rfl) pb
      exact (src x xf).mp ⟨q,hq⟩
    · intro h
      obtain ⟨q,_,xq⟩ := new.fn.2.2 x h
      exact ⟨q,(least' xq).1⟩
  obtain ⟨C,L,sec,edge,wr⟩ := height
  obtain ⟨C',L',sec',edge',wr'⟩ := height'
  obtainₛ X,xp := ⟪w × E⟫ using I
  obtainₛ A,dom := ⟪a ∈ X | SectionPairName(w,E,y,a)⟫
  have dm a : M.mem a A ↔ SectionPairName w E y a := by
    refine (dom a).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨n,nw,x,xE,ax,_⟩ := h
    exact (xp a).mpr ⟨n,nw,x,xE,ax⟩
  obtain ⟨f,ff,onto,rd⟩ := section_pair_name_graph Z real old.real yr oκ pr fs src core sec dm
  obtain ⟨g,gf,onto',rd'⟩ := section_pair_name_graph Z real new.real yr ot pr' fs' src' core' sec' dm
  obtainₛ S,_rel,edges := ⟪a,b ∈ A | ∃ u ∈ C, ∃ v ∈ C, rd_entry0_sat_l(a,u,f) ∧
    rd_entry0_sat_l(b,v,f) ∧ rd_entry0_sat_l(u,v,L)⟫ using I
  have pull a b u v (au : Rd_entry_d a u f) (bv : Rd_entry_d b v f) :
      Rd_entry_d a b S ↔ Rd_entry_d u v L := by
    refine (edges a b).trans ⟨?_,fun h => ⟨ff.input_mem_of_pairMember au,ff.input_mem_of_pairMember bv,
      u,ff.output_mem_of_pairMember au,v,ff.output_mem_of_pairMember bv,au,bv,h⟩⟩
    rintro ⟨_,_,u',_,v',_,au',bv',uv⟩
    exact ff.1.2 _ _ _ au' au ▸ ff.1.2 _ _ _ bv' bv ▸ uv
  have pull' a b u' v' (au' : Rd_entry_d a u' g) (bv' : Rd_entry_d b v' g) :
      Rd_entry_d a b S ↔ Rd_entry_d u' v' L' := by
    obtain ⟨u,_,au⟩ := ff.2.2 a (gf.input_mem_of_pairMember au')
    obtain ⟨v,_,bv⟩ := ff.2.2 b (gf.input_mem_of_pairMember bv')
    obtain ⟨m,y,p,p',mw,yp,yp',tf,tf',tp,tp'⟩ := decode_same_name Z real.1 oκ ot pr pr' old new least
      (fun _ _ h => least' h) ((rd _ _).mp au) ((rd' _ _).mp au')
    obtain ⟨n,x,q,q',nw,xq,xq',sf,sf',sq,sq'⟩ := decode_same_name Z real.1 oκ ot pr pr' old new least
      (fun _ _ h => least' h) ((rd _ _).mp bv) ((rd' _ _).mp bv')
    rw [pull _ _ _ _ au bv,edge.2,edge'.2]
    simp only [ff.output_mem_of_pairMember au,ff.output_mem_of_pairMember bv,
      gf.output_mem_of_pairMember au',gf.output_mem_of_pairMember bv',true_and]
    exact letters_same_step Z real.1 pr pr' old new col nw mw xq xq' yp yp' sf sf' tf tf' sq tp sq' tp'
  obtain ⟨_,F₀,_,wf,law⟩ := true_rank_on_names Z wr ff onto pull
  obtain ⟨_,F₁,_,wf',law'⟩ := true_rank_on_names Z wr' gf onto' pull'
  obtain rfl := wr_unique_l I Z (wf_of_true_rank Z wf) wf wf'
  intro a s s' α β oldName newName oldRank newRank
  exact wf.1.2 a α β ((law a α).mpr ⟨s,(rd a s).mpr oldName,oldRank⟩)
    ((law' a β).mpr ⟨s',(rd' a s').mpr newName,newRank⟩)

#print axioms normalized_section_rank_eq
end UltimateL.Intro.RankMarker
