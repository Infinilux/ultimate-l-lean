import UltimateL_Woodin44NormalizedSectionRanks

/-! A tagged source remains an obstruction after the genuine rank-column
compiler. This is about selection-independent inference from the generic
UB-scale interface, not about the separately specified measured source. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.Woodin44.SectionProfiles UltimateL.Woodin44.TaggedSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem normalized_name_rank_exists {w R E Q F T K₀ y G n x a : M.Domain}
    (real : Baire_d I w R) (yr : M.mem y R) (xR : M.mem x R) (xE : M.mem x E)
    (nw : M.mem n w) (ax : KPair_d M a n x) (ag : SectionDigitsAgree w n x y)
    (fs : Fseq_space_d I w Q F) (core : GhActualLeftCore Z w Q F T R E K₀)
    (height : SectionHeight Z w Q K₀ y G) {p : M.Domain} (left : GhChartLeftmost Z w Q F T x p) :
    ∃ s α, Fn0_d n Q s ∧ M.MemberSubset s p ∧ SectionNodeName Z w Q F T E K₀ y a s ∧
      Rd_entry_d s α G := by
  obtain ⟨s,sf,res,_⟩ := ds_prefix_l I Z real.1 left.1.1 nw
  have sub := (ds_restrict_iff_l I sf left.1.1.1).mp res
  have sk := (core s).mpr ⟨(fs s).mpr ⟨n,nw,sf⟩,x,p,xR,xE,left,sub⟩
  have f := fn0_of_function_l K sf
  obtain ⟨C,L,sec,_,wr⟩ := height
  have mch := (section_match_named_prefix Z real.1 nw
    (fn0_of_function_l K ((real.2 x).mp xR)) (fn0_of_function_l K ((real.2 y).mp yr))
    left.1.1 left.1.2.2 f sub).mpr ag
  obtain ⟨α,sα⟩ := (wr.2.1 s).mp ((sec.2 s sk).mpr ⟨n,nw,f,mch⟩)
  exact ⟨s,α,f,sub,⟨sk,n,nw,x,xE,ax,ag,p,left,f,sub⟩,sα⟩

/-- For the actual old dual-channel tree, take the compiler columns
returned by actual_norm_compiler_columns. If a single original comparison
slice on the resulting normalized tree existed, it would recover A.
It suffices to read the designated name and probe names on one y. No
old rank/projection or original-model edge table is assumed in read. -/
theorem normalized_tag_native_slice_recovers {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {R₀ U h : N.Domain} {w κ Q F b z o clock H E₀ T E K₀ y x₀ n m G A
      θ Q' F' T' K₁ G' S S' V V' : M.Domain}
    (subA : M.MemberSubset A (e.map R₀)) (hf : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) h R₀ R₀)
    (real : Baire_d I w (e.map R₀)) (yr : M.mem y (e.map R₀)) (bw : M.mem b w)
    (nw : M.mem n w) (mw : M.mem m w) (bn : M.SuccessorOf n b) (nm : M.SuccessorOf m n)
    (oκ : M.IsOrdinal κ) (ot : M.IsOrdinal θ)
    (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (fs : Fseq_space_d I w Q F) (fs' : Fseq_space_d I w Q' F')
    (zκ : M.mem z κ) (zo : M.mem z o) (ne : z≠o) (cc : TagClock w b clock)
    (tagged : TaggedTree (M:=M) w κ Q F b z o clock H E₀ T)
    (old : AnchorWords Z w (e.map R₀) E Q S V) (new : AnchorWords Z w (e.map R₀) E Q' S' V')
    (least : ∀ x q, Rd_entry_d x q V → GhChartLeftmost Z w Q F T x q)
    (src : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ M.mem x E))
    (tree : GhNormTree (M:=M) F' V' T') (col : ColumnAgreement (N:=M) E V V')
    (core : GhActualLeftCore Z w Q F T (e.map R₀) E K₀)
    (core' : GhActualLeftCore Z w Q' F' T' (e.map R₀) E K₁)
    (height : SectionHeight Z w Q K₀ y G) (height' : SectionHeight Z w Q' K₁ y G')
    (noH : ∀ x, M.mem x (e.map R₀) → SectionDigitsAgree w m x y → ¬ Tp_projection_d I w w Q F H x)
    (x₀E : M.mem x₀ E) (ag₀ : SectionDigitsAgree w m x₀ y)
    (test : ∀ r x : N.Domain, Rd_entry_d r x h →
      M.mem (e.map x) E ∧ SectionDigitsAgree w n (e.map x) y ∧
      (M.mem (e.map r) A ↔ Tp_projection_d I w w Q F H (e.map x)))
    (read : ∀ r x : N.Domain, Rd_entry_d r x h → ∀ a₀ a t₀ t β α,
      KPair_d M a₀ n x₀ → KPair_d M a n (e.map x) →
      SectionNodeName Z w Q' F' T' E K₁ y a₀ t₀ → SectionNodeName Z w Q' F' T' E K₁ y a t →
      Rd_entry_d t₀ β G' → Rd_entry_d t α G' → (N.mem r U ↔ β=α ∨ M.mem β α)) :
    ∃ A₀ : N.Domain, e.map A₀=A := by
  have least' := fun {x q} => @normalized_anchor_is_leftmost _ Z w (e.map R₀) E κ θ Q Q' F F'
    S S' V V' T T' x q real.1 pr pr' fs fs' old new least tree col
  have ranks := normalized_section_rank_eq Z real yr oκ ot pr pr' fs fs' old new least src tree col
    core core' height height'
  obtain ⟨a₀,tag₀⟩ := I.total n x₀
  obtain ⟨p₀,_,xp₀⟩ := old.fn.2.2 x₀ x₀E
  obtain ⟨p₁,_,xp₁⟩ := new.fn.2.2 x₀ x₀E
  have ag₀n : SectionDigitsAgree w n x₀ y := fun i ii => ag₀ i ((nm i).mpr (.inl ii))
  have x₀R := old.real x₀ x₀E
  obtain ⟨s₀,β,sf,sp,n₀,sr⟩ := normalized_name_rank_exists Z real yr x₀R x₀E nw tag₀ ag₀n
    fs core height (least _ _ xp₀)
  obtain ⟨t₀,β',_,_,n₁,tr⟩ := normalized_name_rank_exists Z real yr x₀R x₀E nw tag₀ ag₀n
    fs' core' height' (least' xp₁)
  obtain rfl := ranks a₀ s₀ t₀ β β' n₀ n₁ sr tr
  apply tagged_comparison_native_slice_recovers Z W e subA hf real yr bw nw mw bn nm oκ pr fs
    zκ zo ne cc tagged core height src noH x₀R x₀E (least _ _ xp₀) ag₀ sf sp sr test
  intro r x rx p s α l sf' sp' sα
  obtain ⟨xE,ag,_⟩ := test _ _ rx
  obtain ⟨a,ax⟩ := I.total n (e.map x)
  obtain ⟨q,_,xq⟩ := new.fn.2.2 _ xE
  have xR := old.real _ xE
  obtain ⟨t,α',_,_,tn,tα⟩ := normalized_name_rank_exists Z real yr xR xE nw ax ag
    fs' core' height' (least' xq)
  have sK := (core s).mpr ⟨(fs s).mpr ⟨n,nw,fn0_function_l K sf'⟩,e.map x,p,xR,xE,l,sp'⟩
  have sn : SectionNodeName Z w Q F T E K₀ y a s :=
    ⟨sK,n,nw,e.map x,xE,ax,ag,p,l,sf',sp'⟩
  obtain rfl := ranks a s t α α' sn tn sα tα
  exact read r x rx a₀ a t₀ t β α tag₀ ax n₁ tn tr tα

#print axioms normalized_tag_native_slice_recovers
end UltimateL.Intro.RankMarker
