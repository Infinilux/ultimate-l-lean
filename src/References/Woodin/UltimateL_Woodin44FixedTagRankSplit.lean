import UltimateL_Woodin44FixedTagBuild
import UltimateL_Woodin44SectionRankSlices
import UltimateL_Woodin44LeftmostProfileTree

/-! Actual source-dependence test. A true first-lane node is a leaf
when that lane has no positive real in the next real cylinder.
Every second-lane node over the same prefix is literally identical
to a reference second-lane node which has a successor. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax
open UltimateL.Sealing UltimateL.Intro.RankMarker UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem same_tag_prefix {w κ Q G b z o c H E T x x' y p p' n a a' d d' t : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w) (sn : M.SuccessorOf n b)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (br : GhChartBranch Z w Q G T x p) (br' : GhChartBranch Z w Q G T x' p')
    (yf : Fn0_d w w y) (ag : SectionDigitsAgree w n x y) (ag' : SectionDigitsAgree w n x' y)
    (af : Fn0_d n Q a) (af' : Fn0_d n Q a')
    (sub : M.MemberSubset a p) (sub' : M.MemberSubset a' p')
    (mark : AtDigit (M:=M) Q p b d t) (mark' : AtDigit (M:=M) Q p' b d' t) :
    a=a' := by
  apply af.ext_l Z.1 af'
  intro i ii
  obtain ⟨u,uQ,iu⟩ := af.2.1 i ii
  obtain ⟨v,vQ,iv⟩ := af'.2.1 i ii
  obtain ⟨r,rw,h,hκ,uh⟩ := (pair u).mp uQ
  obtain ⟨r',r'w,h',h'κ,vh⟩ := (pair v).mp vQ
  have du : AtDigit (M:=M) Q p i r h := push_digit ⟨u,uQ,iu,uh⟩ sub
  have dv : AtDigit (M:=M) Q p' i r' h' := push_digit ⟨v,vQ,iv,vh⟩ sub'
  have xr := (br.2.2.2 i r).mpr ⟨u,h,iu.elim (fun k hk => ⟨k,hk.1,sub k hk.2⟩),uh⟩
  have xr' := (br'.2.2.2 i r').mpr ⟨v,h',iv.elim (fun k hk => ⟨k,hk.1,sub' k hk.2⟩),vh⟩
  have rr := (fn0_function_l K yf).1.2 i r r' (ag i ii r rw xr) (ag' i ii r' r'w xr')
  have hh : h=h' := by
    rcases (sn i).mp ii with ib|eq
    · exact (actual_tagged_branch_padding Z hw bw pair space tagged br ib du).trans
        (actual_tagged_branch_padding Z hw bw pair space tagged br' ib dv).symm
    · have eq' := Z.1.eq_of_same_members i b eq
      subst i
      exact ((digit_unique Z (fn0_of_function_l K br.1) du mark).2).trans
        (digit_unique Z (fn0_of_function_l K br'.1) dv mark').2.symm
  have uv := I.unique uh (by rw [rr,hh]; exact vh)
  exact ⟨u,iu,uv.symm ▸ iv⟩

include Z in
/-- True first-lane prefix has no actual child along the next negative
digit. The hypothetical child is in the genuine leftmost core, so
its supporting positive real necessarily lies in the first lane. -/
theorem first_tag_actual_leaf {w κ Q G b z o c H E T R B K₀ y p x n m a d V S : M.Domain}
    (real : Baire_d I w R) (yr : M.mem y R) (bw : M.mem b w)
    (nw : M.mem n w) (mw : M.mem m w)
    (bn : M.SuccessorOf n b) (nm : M.SuccessorOf m n)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (zo : M.mem z o) (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (core : GhActualLeftCore Z w Q G T R B K₀)
    (sec : Mh_section_d w Q K₀ y V) (edge : Edge_d I w V S)
    (noH : ∀ x, M.mem x R → SectionDigitsAgree w m x y → ¬ Tp_projection_d I w w Q G H x)
    (left : GhChartLeftmost Z w Q G T x p)
    (af : Fn0_d n Q a) (sub : M.MemberSubset a p) (mark : AtDigit (M:=M) Q p b d z) :
    ∀ v, M.mem v V → ¬ Rd_entry_d v a S := by
  intro v vV va
  obtain ⟨k,kw,vf,vmatch⟩ := (sec.2 v (sec.1 v vV)).mp vV
  have step := ((edge.2 a v).mp va).2.2
  obtain ⟨succ,av⟩ := (tree_step_iff_l I Z real.1 nw kw (fn0_function_l K af) (fn0_function_l K vf)).mp step
  have eq := succ.eq Z.1 nm
  subst k
  obtain ⟨_,x',p',xr',xb',left',vp'⟩ := (core v).mp (sec.1 v vV)
  have xf := fn0_of_function_l K ((real.2 x').mp xr')
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  have ag := (section_match_named_prefix Z real.1 mw xf yf left'.1.1 left'.1.2.2 vf vp').mp vmatch
  have md := prefix_digit Z (fn0_of_function_l K left.1.1)
    ((ds_restrict_iff_l I (fn0_function_l K af) left.1.1.1).mpr sub) bn.predecessor_mem mark
  have mp' := push_digit (push_digit md av) vp'
  obtain ⟨d',t,mt,_,law⟩ := actual_tagged_leftmost_mark Z real.1 bw pair space zκ zo ne cc tagged left'
  have tz := (digit_unique Z (fn0_of_function_l K left'.1.1) mt mp').2
  exact noH x' xr' ag (law.mp tz)

include Z in
/-- The actual original-section comparison in a tagged source reads
exactly nonmembership of the tested x in the first old projection.
The reference x' really has a child along the next digit; every valid
test real agrees with y through the marked prefix. -/
theorem actual_tagged_section_rank_split {w κ Q G b z o c H E T R B K₀ y x x' p p'
    n m a a' F α β : M.Domain}
    (real : Baire_d I w R) (yr : M.mem y R) (bw : M.mem b w)
    (nw : M.mem n w) (mw : M.mem m w)
    (bn : M.SuccessorOf n b) (nm : M.SuccessorOf m n)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (zo : M.mem z o) (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (core : GhActualLeftCore Z w Q G T R B K₀)
    (height : SectionHeight Z w Q K₀ y F)
    (noH : ∀ x, M.mem x R → SectionDigitsAgree w m x y → ¬ Tp_projection_d I w w Q G H x)
    (xr' : M.mem x' R) (xb' : M.mem x' B)
    (left : GhChartLeftmost Z w Q G T x p) (left' : GhChartLeftmost Z w Q G T x' p')
    (ag : SectionDigitsAgree w n x y) (ag' : SectionDigitsAgree w m x' y)
    (af : Fn0_d n Q a) (af' : Fn0_d n Q a')
    (sub : M.MemberSubset a p) (sub' : M.MemberSubset a' p')
    (aα : Rd_entry_d a α F) (a'β : Rd_entry_d a' β F) :
    (β=α ∨ M.mem β α) ↔ ¬ Tp_projection_d I w w Q G H x := by
  obtain ⟨V,S,sec,edge,wr⟩ := height
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  have xf' := fn0_of_function_l K ((real.2 x').mp xr')
  obtain ⟨d,t,mark,range,law⟩ := actual_tagged_leftmost_mark Z real.1 bw pair space zκ zo ne cc tagged left
  obtain ⟨d',t',mark',range',law'⟩ := actual_tagged_leftmost_mark Z real.1 bw pair space zκ zo ne cc tagged left'
  have tag' : t'=o := range'.elim (fun eq => (noH x' xr' ag' (law'.mp eq)).elim) id
  obtain ⟨v,vf,vc,_⟩ := ds_prefix_l I Z real.1 left'.1.1 mw
  have vp := (ds_restrict_iff_l I vf left'.1.1.1).mp vc
  have vG := (space v).mpr ⟨m,mw,vf⟩
  have vK := (core v).mpr ⟨vG,x',p',xr',xb',left',vp⟩
  have vmatch := (section_match_named_prefix Z real.1 mw xf' yf left'.1.1 left'.1.2.2
    (fn0_of_function_l K vf) vp).mpr ag'
  have vV := (sec.2 v vK).mpr ⟨m,mw,fn0_of_function_l K vf,vmatch⟩
  have a'v := ds_prefix_mono_l I (fn0_function_l K af') vf.1
    ((ds_restrict_iff_l I (fn0_function_l K af') left'.1.1.1).mpr sub') vc
    (fun i ii => (nm i).mpr (.inl ii))
  have st := (tree_step_iff_l I Z real.1 nw mw (fn0_function_l K af') vf).mpr ⟨nm,a'v⟩
  have va' := (edge.2 a' v).mpr ⟨(wr.2.1 a').mpr ⟨β,a'β⟩,vV,st⟩
  obtain ⟨δ,vδ⟩ := (wr.2.1 v).mp vV
  have δβ := ((wr.2.2 a' β a'β).2 δ).mpr ⟨v,δ,vV,va',vδ,.inl rfl⟩
  constructor
  · intro cmp hit
    have tz := law.mpr hit
    have leaf := first_tag_actual_leaf Z real yr bw nw mw bn nm pair space zκ zo ne cc tagged
      core sec edge noH left af sub (tz ▸ mark)
    have zero := (rank_zero_iff Z wr aα).mpr leaf
    exact cmp.elim (fun eq => zero δ (eq ▸ δβ)) (fun lt => zero β lt)
  · intro nH
    have tag : t=o := range.elim (fun eq => (nH (law.mp eq)).elim) id
    have ag'n : SectionDigitsAgree w n x' y := fun i ii d dw id =>
      ag' i ((nm i).mpr (.inl ii)) d dw id
    have eq := same_tag_prefix Z real.1 bw bn pair space tagged left.1 left'.1 yf ag ag'n
      af af' sub sub' (tag ▸ mark) (tag' ▸ mark')
    have eqr := wr.1.2 a α β aα (eq.symm ▸ a'β)
    exact .inl eqr.symm

include Z in
/-- Actual conditional nonreturn endpoint. The original-model real
map may be any given actual function; in the intended application it
is continuous and injective into the first-vs-second digit cylinder.
Given the genuine native source trees and tagged rank split, any
native unary comparison slice would recover the actual outer real set.
No rank value or node code is imported into N by hypothesis. -/
theorem tagged_comparison_native_slice_recovers {N : Structure.{0}} (W : N.Models ZF)
    (e : FullMap N M) {R₀ U h : N.Domain}
    {w κ Q G b z o c H E T B K₀ y x' p' n m a' F β A : M.Domain}
    (subA : M.MemberSubset A (e.map R₀))
    (hf : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) h R₀ R₀)
    (real : Baire_d I w (e.map R₀)) (yr : M.mem y (e.map R₀)) (bw : M.mem b w)
    (nw : M.mem n w) (mw : M.mem m w)
    (bn : M.SuccessorOf n b) (nm : M.SuccessorOf m n)
    (ord : M.IsOrdinal κ) (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (zo : M.mem z o) (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (core : GhActualLeftCore Z w Q G T (e.map R₀) B K₀)
    (height : SectionHeight Z w Q K₀ y F)
    (projection : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q G T x ↔ M.mem x B))
    (noH : ∀ x, M.mem x (e.map R₀) → SectionDigitsAgree w m x y → ¬ Tp_projection_d I w w Q G H x)
    (xr' : M.mem x' (e.map R₀)) (xb' : M.mem x' B)
    (left' : GhChartLeftmost Z w Q G T x' p') (ag' : SectionDigitsAgree w m x' y)
    (af' : Fn0_d n Q a') (sub' : M.MemberSubset a' p') (a'β : Rd_entry_d a' β F)
    (test : ∀ r x : N.Domain, Rd_entry_d r x h →
      M.mem (e.map x) B ∧ SectionDigitsAgree w n (e.map x) y ∧
      (M.mem (e.map r) A ↔ Tp_projection_d I w w Q G H (e.map x)))
    (read : ∀ r x : N.Domain, Rd_entry_d r x h → ∀ p a α,
      GhChartLeftmost Z w Q G T (e.map x) p → Fn0_d n Q a → M.MemberSubset a p →
      Rd_entry_d a α F → (N.mem r U ↔ β=α ∨ M.mem β α)) :
    ∃ A₀ : N.Domain, e.map A₀=A := by
  obtain ⟨V,S,sec,edge,wr⟩ := height
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  have law r (rr : N.mem r R₀) : N.mem r U ↔ ¬ M.mem (e.map r) A := by
    obtain ⟨x,xr,rx⟩ := hf.2.2 r rr
    have xR := e.mem.mpr xr
    have xf := fn0_of_function_l K ((real.2 (e.map x)).mp xR)
    obtain ⟨xb,ag,ta⟩ := test r x rx
    obtain ⟨p,left⟩ := gh_chart_leftmost_exists Z real.1 ord pair space ((projection (e.map x) xf).mpr xb)
    obtain ⟨a,af,ac,_⟩ := ds_prefix_l I Z real.1 left.1.1 nw
    have sub := (ds_restrict_iff_l I af left.1.1.1).mp ac
    have aK := (core a).mpr ⟨(space a).mpr ⟨n,nw,af⟩,e.map x,p,xR,xb,left,sub⟩
    have am := (section_match_named_prefix Z real.1 nw xf yf left.1.1 left.1.2.2
      (fn0_of_function_l K af) sub).mpr ag
    have aV := (sec.2 a aK).mpr ⟨n,nw,fn0_of_function_l K af,am⟩
    obtain ⟨α,aα⟩ := (wr.2.1 a).mp aV
    exact (read r x rx p a α left (fn0_of_function_l K af) sub aα).trans
      ((actual_tagged_section_rank_split Z real yr bw nw mw bn nm pair space zκ zo ne cc tagged core
        ⟨V,S,sec,edge,wr⟩ noH xr' xb' left left' ag ag' (fn0_of_function_l K af) af' sub sub' aα a'β).trans
        (not_congr ta.symm))
  obtainₛ A₀,rd := ⟪r ∈ R₀ | ¬ r ∈ U⟫
  refine ⟨A₀,Z.1.eq_of_same_members _ _ (fun x => ⟨?_,?_⟩)⟩
  · intro xa
    obtain ⟨r,rA,rfl⟩ := (e.full A₀ x).mp xa
    obtain ⟨rr,rU⟩ := (rd r).mp rA
    apply Classical.byContradiction
    intro na
    exact rU ((law r rr).mpr na)
  · intro xa
    obtain ⟨r,rr,rfl⟩ := (e.full R₀ x).mp (subA x xa)
    exact e.mem.mpr ((rd r).mpr ⟨rr,fun ru => ((law r rr).mp ru) xa⟩)

#print axioms tagged_comparison_native_slice_recovers
#print axioms actual_tagged_section_rank_split
#print axioms same_tag_prefix
#print axioms first_tag_actual_leaf
end UltimateL.Woodin44.TaggedSource
