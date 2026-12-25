import UltimateL_Woodin44NamedRankReturn
import UltimateL_Woodin44ActualProfileNames

/-! The real-name carrier of the negative section is already an
original-model set, independent of its missing ordinal witness
labels. Use actual (n,x) names (n a natural, x a genuine positive
real) which agree with y up to n. Every actual node of the prescribed
leftmost core section has such a name, and each name selects one node.
This removes the carrier/coverage obligation from the return step. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate SectionDigitsAgree / sectionDigitsAgree_m (w n x y) in M :=
  ⟪∀ i ∈ n, ∀ a ∈ w, rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,a,y)⟫

theorem sectionDigitsAgree_delta {k} (w n x y : Term k) :
    (sectionDigitsAgree_m w n x y).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

set_predicate SectionPairName / sectionPairName_m (w B y a) in M :=
  ⟪∃ n ∈ w, ∃ x ∈ B, kpair0_sat_l(a,n,x) ∧ SectionDigitsAgree(w,n,x,y)⟫

theorem sectionPairName_delta {k} (w B y a : Term k) :
    (sectionPairName_m w B y a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (sectionDigitsAgree_delta ..)))

/-- Compatibility with a named actual node is exactly agreement of
the input real with the negative real's finite digit prefix. -/
theorem section_match_named_prefix {w n Q x y b h : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (bf : M.IsSetFunctionFromTo J b w Q)
    (left : M.IsLeftFunctionProjection J x b w w)
    (hf : Fn0_d n Q h) (sub : M.MemberSubset h b) :
    Mh_match_d n w Q y h ↔ SectionDigitsAgree w n x y := by
  have lift i a (ia : Rd_entry_d i a h) : Rd_entry_d i a b :=
    ia.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
  have ow := hw.isOrdinal K
  constructor
  · intro mch i ii a aw ia
    have iw := ow.transitive n nw i ii
    obtain ⟨v,vw,iv⟩ := yf.2.1 i iw
    obtain ⟨p,pQ,ip,s,sp,k,ks,pvk⟩ := mch i ii v vw iv
    obtain ⟨p',k',ip',pak⟩ := (left.2 i a).mp ia
    obtain rfl := bf.1.2 i p p' (lift i p ip) ip'
    exact (J.injective pvk pak).1 ▸ iv
  · intro agree i ii a aw ia
    have iw := ow.transitive n nw i ii
    obtain ⟨a',a'w,ia'⟩ := xf.2.1 i iw
    have eq := (fn0_function_l K yf).1.2 i a a' ia (agree i ii a' a'w ia')
    have xa : Rd_entry_d i a x := eq.symm ▸ ia'
    obtain ⟨p,k,ip,pak⟩ := (left.2 i a).mp xa
    obtain ⟨q,qQ,iq⟩ := hf.2.1 i ii
    obtain rfl := bf.1.2 i p q ip (lift i q iq)
    obtain ⟨s,sp,ks⟩ := (kpair_union_l M pak k).mpr (.inr rfl)
    exact ⟨p,qQ,iq,s,sp,k,ks,pak⟩

set_predicate SectionNodeName / sectionNodeName_m (w Q H T B K₀ y a h) in M using Z, Z.1, J :=
  ⟪h ∈ K₀ ∧ ∃ n ∈ w, ∃ x ∈ B, kpair0_sat_l(a,n,x) ∧ SectionDigitsAgree(w,n,x,y) ∧
    ∃ b, GhChartLeftmost(w,Q,H,T,x,b) ∧ Fn0_d(n,Q,h) ∧ h ⊆ b⟫

/-- The actual pair-name domain and the section's native nodes are
connected by a genuine onto map, with all leftmost branch choices
performed canonically in D. -/
theorem section_pair_name_graph {w κ Q H T R B K₀ y C A : M.Domain}
    (real : Baire_d J w R) (subB : M.MemberSubset B R) (yr : M.mem y R)
    (ord : M.IsOrdinal κ) (prod : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (proj : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B))
    (core : GhActualLeftCore Z w Q H T R B K₀)
    (sec : Mh_section_d w Q K₀ y C)
    (domain : ∀ a, M.mem a A ↔ SectionPairName w B y a) :
    ∃ f, M.IsSetFunctionFromTo J f A C ∧ M.IsSetSurjectiveOnto J f A C ∧
      ∀ a h, Rd_entry_d a h f ↔ SectionNodeName Z w Q H T B K₀ y a h := by
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  have nodeC a h (name : SectionNodeName Z w Q H T B K₀ y a h) : M.mem h C := by
    obtain ⟨hk,n,nw,x,xb,ax,ag,b,left,hf,hb⟩ := name
    have xf := fn0_of_function_l K ((real.2 x).mp (subB x xb))
    have mch := (section_match_named_prefix Z real.1 nw xf yf left.1.1 left.1.2.2 hf hb).mpr ag
    exact (sec.2 h hk).mpr ⟨n,nw,hf,mch⟩
  obtainₛ (point) f,ff,read := ⟪a ∈ A ↦ h ∈ C | SectionNodeName(w,Q,H,T,B,K₀,y,a,h)⟫ using J
  case total =>
    intro a aa
    obtain ⟨n,nw,x,xb,ax,ag⟩ := (domain a).mp aa
    have xf := fn0_of_function_l K ((real.2 x).mp (subB x xb))
    obtain ⟨b,left⟩ := gh_chart_leftmost_exists Z real.1 ord prod space ((proj x xf).mpr xb)
    obtain ⟨h,hf,hr,_⟩ := ds_prefix_l J Z real.1 left.1.1 nw
    have hb := (ds_restrict_iff_l J hf left.1.1.1).mp hr
    have hH := (space h).mpr ⟨n,nw,hf⟩
    have hk := (core h).mpr ⟨hH,x,b,subB x xb,xb,left,hb⟩
    exact ⟨h,hk,n,nw,x,xb,ax,ag,b,left,fn0_of_function_l K hf,hb⟩
  case unique =>
    intro a _ h h' name name'
    obtain ⟨_,n,nw,x,xb,ax,_,b,left,hf,hb⟩ := name
    obtain ⟨_,m,_,x',_,ax',_,b',left',gf,gb⟩ := name'
    obtain ⟨rfl,rfl⟩ := J.injective ax ax'
    obtain rfl := gh_chart_leftmost_unique Z real.1 ord prod left left'
    apply hf.ext_l Z.1 gf
    intro i iw
    obtain ⟨v,vQ,iv⟩ := hf.2.1 i iw
    obtain ⟨v',_,iv'⟩ := gf.2.1 i iw
    have lift {s a} (r : Rd_entry_d i a s) (sub : M.MemberSubset s b) : Rd_entry_d i a b :=
      r.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
    exact ⟨v,iv,left.1.1.1.2 i v' v (lift iv' gb) (lift iv hb) ▸ iv'⟩
  have law a h : Rd_entry_d a h f ↔ SectionNodeName Z w Q H T B K₀ y a h := by
    refine (read a h).trans ⟨And.right,fun name => ⟨?_,name⟩⟩
    obtain ⟨_,n,nw,x,xb,ax,ag,_,_,_,_⟩ := name
    exact (domain a).mpr ⟨n,nw,x,xb,ax,ag⟩
  refine ⟨f,ff,?_,law⟩
  intro h hc
  have hk := sec.1 h hc
  obtain ⟨n,nw,hf,mch⟩ := (sec.2 h hk).mp hc
  obtain ⟨_,x,b,xr,xb,left,hb⟩ := (core h).mp hk
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have ag := (section_match_named_prefix Z real.1 nw xf yf left.1.1 left.1.2.2 hf hb).mp mch
  obtain ⟨a,ax⟩ := J.total n x
  have name : SectionNodeName Z w Q H T B K₀ y a h := ⟨hk,n,nw,x,xb,ax,ag,b,left,hf,hb⟩
  exact ⟨a,(ff.input_mem_of_pairMember ((law a h).mpr name)),(law a h).mpr name⟩

include Z

/-- The complete valid-name carrier of each actual negative section
is in N, unconditionally (no edge or rank comparison assumption).
Every element of the outer carrier is in the full image of this
original domain. -/
theorem section_pair_name_domain_original {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) (w B y : L.Domain) :
    ∃ A : L.Domain, (∀ a, L.mem a A ↔ SectionPairName w B y a) ∧
      ∀ a, M.mem a (e.map A) ↔ SectionPairName (e.map w) (e.map B) (e.map y) a := by
  let I := kp_pair_l (ZF.modelsKP W)
  obtainₛ X,prod := ⟪w × B⟫ using I
  obtainₛ A,read := ⟪a ∈ X | SectionPairName(w,B,y,a)⟫
  have law a : L.mem a A ↔ SectionPairName w B y a := by
    exact (read a).trans ⟨And.right,fun h => by
      obtain ⟨n,nw,x,xb,ax,ag⟩ := h
      exact ⟨(prod a).mpr ⟨n,nw,x,xb,ax⟩,⟨n,nw,x,xb,ax,ag⟩⟩⟩
  have up a : SectionPairName w B y a ↔ SectionPairName (e.map w) (e.map B) (e.map y) (e.map a) := by
    let ρ : Env L 4 := ⟨fun i => [w,B,y,a].get i,fun _ => w⟩
    exact (sectionPairName_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l e.map e.inj e.full (sectionPairName_delta ..) ρ).trans
        (sectionPairName_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  have xp : M.IsCartesianProduct J (e.map X) (e.map w) (e.map B) :=
    image_product_l e.map e.inj e.full prod
  refine ⟨A,law,fun a => ?_⟩
  constructor
  · intro aa
    obtain ⟨a',aA,rfl⟩ := (e.full A a).mp aa
    exact (up a').mp ((law a').mp aA)
  · intro h
    obtain ⟨n,nw,x,xb,ax,ag⟩ := h
    obtain ⟨a',_,rfl⟩ := (e.full X a).mp ((xp a).mpr ⟨n,nw,x,xb,ax⟩)
    exact e.mem.mpr ((law a').mpr ((up a').mpr ⟨n,nw,x,xb,ax,ag⟩))

/-- For the actual original leftmost core, only the named direct
child relation is needed from N. The complete domain of each
negative section and its canonical node map are constructed from
the native positive set B and the genuine y themselves. -/
theorem section_comparison_of_original_edges {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) {w B y S : L.Domain} {κ Q H T R K₀ G : M.Domain}
    (real : Baire_d J (e.map w) R) (subB : M.MemberSubset (e.map B) R)
    (yr : M.mem (e.map y) R) (ord : M.IsOrdinal κ)
    (prod : M.IsCartesianProduct J Q (e.map w) κ)
    (space : Fseq_space_d J (e.map w) Q H)
    (proj : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) Q H T x ↔ M.mem x (e.map B)))
    (core : GhActualLeftCore Z (e.map w) Q H T R (e.map B) K₀)
    (height : SectionHeight Z (e.map w) Q K₀ (e.map y) G)
    (edges : ∀ a b : L.Domain, ∀ c d,
      SectionNodeName Z (e.map w) Q H T (e.map B) K₀ (e.map y) (e.map a) c →
      SectionNodeName Z (e.map w) Q H T (e.map B) K₀ (e.map y) (e.map b) d →
      (Rd_entry_d a b S ↔ Step_d J (e.map w) d c)) :
    ∃ A O : L.Domain, (∀ a, L.mem a A ↔ SectionPairName w B y a) ∧
      ∀ a b : L.Domain, ∀ c d α β,
        SectionNodeName Z (e.map w) Q H T (e.map B) K₀ (e.map y) (e.map a) c →
        SectionNodeName Z (e.map w) Q H T (e.map B) K₀ (e.map y) (e.map b) d →
        Rd_entry_d c α G → Rd_entry_d d β G →
        (Rd_entry_d a b O ↔ α=β ∨ M.mem α β) := by
  obtain ⟨A,read,up⟩ := section_pair_name_domain_original Z W e w B y
  obtain ⟨C,D,sec,edge,wr⟩ := height
  obtain ⟨f,fn,onto,law⟩ := section_pair_name_graph Z real subB yr ord prod space proj core sec up
  have ok a b c d (ac : Rd_entry_d (e.map a) c f) (bd : Rd_entry_d (e.map b) d f) :
      Rd_entry_d a b S ↔ Rd_entry_d c d D := by
    exact (edges a b c d ((law _ _).mp ac) ((law _ _).mp bd)).trans
      ⟨fun st => (edge.2 d c).mpr ⟨fn.output_mem_of_pairMember bd,fn.output_mem_of_pairMember ac,st⟩,
      fun dc => ((edge.2 d c).mp dc).2.2⟩
  obtain ⟨_,_,O,_,_,_,out⟩ := named_rank_comparison_return Z W e wr fn onto ok
  exact ⟨A,O,read,fun a b c d α β ac bd ca db =>
    out a b c d α β ((law _ _).mpr ac) ((law _ _).mpr bd) ca db⟩

#print axioms section_comparison_of_original_edges
#print axioms section_pair_name_domain_original
#print axioms section_match_named_prefix
#print axioms section_pair_name_graph
end UltimateL.Intro.RankMarker
