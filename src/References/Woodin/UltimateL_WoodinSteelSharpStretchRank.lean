import UltimateL_WoodinSteelSharpStretchSupport
/-! Choice-free arbitrary ordinal stretches in the comparison model.
Adapted from YesMetaZFC Model/SetTheory/EM/BlueprintLong{,Quotient}.lean
(pinned fdf328e5e071), copyright 2026 lanxinge and the YesMetaZFC
contributors, Apache-2.0 (third_party/YesMetaZFC/LICENSE and NOTICE).
Replace both AC cardinal bounds with direct natural addresses for a chain
of finite supports. Dependent choice is used only to detect ill-foundedness. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
private set_predicate Bl_seen_d / bl_seen_m (s p i a) in M :=
  ⟪∃ t l w, rd_entry0_sat_l(i, t, s) ∧ kpair0_sat_l(t, l, w) ∧ bl_uses_sat_l(p, w, a)⟫


theoremₛ stretch_place {ω κ α H e S}
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (card : M.IsCardinal I κ)
    (oa : M.IsOrdinal α) (sub : M.MemberSubset S α) (cnt : M.CardinalLessOrEqual I S ω)
    (eH : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ) :
    ∃ f, M.IsSetFunctionFromTo I f S H ∧ Bl_place_d Z H f := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨R,β,read,order,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I oa sub
  have ob := type.isOrdinal Z I order
  obtain_dep ⟨g,cl,onto⟩ := type
  have gf : M.IsSetFunctionFromTo I g S β :=
    ⟨cl.1,cl.2.1,fun x hx => ((cl.2.1 x).mp hx).imp fun y h => ⟨(onto y).mpr ⟨x,h⟩,h⟩⟩
  have gj : M.IsSetBijectionFromTo I g S β :=
    ⟨⟨gf,cl.isSetInjective Z I order⟩,fun y hy => ((onto y).mp hy).imp fun x hx =>
      ⟨gf.input_mem_of_pairMember hx,hx⟩⟩
  obtainₛ j, bj := ⟪invₛ(g)⟫ via gj
  obtain_dep ⟨i,ii⟩ := cnt
  have small : M.CardinalLessOrEqual I β ω := ZF.exists_compositionInjection Z I bj.1 ii
  have βκ : M.mem β κ := by
    rcases Structure.IsOrdinal.trichotomy Z.1 ob oκ (KP.difference_exists_d k)
      (KP.intersection_exists_d k β κ) with eq | lt | gt
    · have h : M.CardinalLessOrEqual I κ ω := Z.1.eq_of_same_members β κ eq ▸ small
      exact (card.2 ω wκ (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (oκ.transitive ω wκ)) h)).elim
    · exact lt
    · obtainₛ l, hl := ⟪κ ↪ β⟫ using I via (ob.transitive κ gt)
      obtain_dep ⟨q,hq⟩ := small
      exact (card.2 ω wκ (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (oκ.transitive ω wκ)) (ZF.exists_compositionInjection Z I hl hq))).elim
  obtainₛ f, ff, comp := ⟪e ∘ g⟫ via (gf.mono_target_l I (oκ.transitive β βκ)), eH
  refine ⟨f,ff,⟨S,ff⟩,fun a b x y ab ax by' => ?_⟩
  obtain_dep ⟨_,i,ai,ix⟩ := (comp a x).mp ax
  obtain_dep ⟨_,j,bj,jy⟩ := (comp b y).mp by'
  have ij := (cl.relation_iff_mem Z I order ai bj).mp
    ((read a b).mpr ⟨gf.input_mem_of_pairMember ai,gf.input_mem_of_pairMember bj,ab⟩)
  balance [inc.2, eH.input_mem_of_pairMember]

theoremₛ stretch_edge_rank {ω κ α H e B B₀ c X C S T D K o p}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (card : M.IsCardinal I κ) (wκ : M.mem ω κ) (oa : M.IsOrdinal α) (eH : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (subB : M.MemberSubset B₀ X) (subH : M.MemberSubset H X)
    (weak : Wsk_d I ω c X B C S T D K) (ne : o≠p) :
    ∃ A W F R β k, Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d I ω A W ∧
      M.IsCartesianProduct I F T W ∧
      (∀ a b, Rd_entry_d a b R ↔ M.mem a F ∧ M.mem b F ∧ Bl_edge_d Z ω c X B o p H a b) ∧
      M.IsOrdinal β ∧ Fn0_d F β k ∧
      ∀ a b x y, Rd_entry_d a b R → Rd_entry_d a x k → Rd_entry_d b y k → M.mem x y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A,abc⟩ := bl_alphabet_l Z α B₀ o p ne
  obtain_dep ⟨W,words⟩ := ZF.fseq_space_exists_l I Z hw A
  obtainₛ F, terms := ⟪T × W⟫ using I
  obtainₛ R, _rel, edge := ⟪a, b ∈ F | Bl_edge_d(ω, c, X, B, o, p, H, a, b)⟫ using I
  have wf : Wf_rel_d F R := by
    apply wf_of_no_desc_l Z dc
    intro h hh desc
    let ρ : Env M 2 := ⟨fun i => [h,p].get i,fun _ => p⟩
    let ψ : BinarySchema 2 := {
      code := closedₛ[bl_seen_m_freeClosed _ _ _ _ rfl rfl rfl rfl] bl_seen_m (.bound 2) (.bound 3) (.bound 1) .newest }
    have uses i a : ψ.denote ρ i a ↔ ∃ t l w, Rd_entry_d i t h ∧
        KPair_d M t l w ∧ Bl_uses_d p w a := readₛ bl_seen_sat_l Z.1 ((ρ.push i).push a) ..
    obtainₛ U, hU := ⟪a ∈ α | ∃ i ∈ ω, Bl_seen_d(h, p, i, a)⟫
    have support a : M.mem a U ↔ M.mem a α ∧ ∃ i, M.mem i ω ∧ ψ.denote ρ i a :=
      (hU a).trans (and_congr_right fun _ => exists_congr fun i =>
        and_congr_right fun _ => (uses i a).symm)
    have useα {n w a} (fn : M.IsSetFunctionFromTo I w n A) (ha : Bl_uses_d p w a) : M.mem a α := by
      obtain_dep ⟨i,b,ib,ba⟩ := ha
      rcases (abc.read b).mp (fn.output_mem_of_pairMember ib) with ⟨v,vB,bv⟩ | ⟨v,vα,bv⟩
      · exact (ne (kpair_injective_l M bv ba).1).elim
      · exact (kpair_injective_l M bv ba).2 ▸ vα
    have cnt : M.CardinalLessOrEqual I U ω := by
      apply union_term_support_countable Z hw terms words hh
      intro a ha
      obtain ⟨i,_,read⟩ := ((support a).mp ha).2
      obtain ⟨t,l,w,it,tl,wa⟩ := (uses i a).mp read
      exact ⟨i,t,l,w,it,tl,wa⟩
    obtain_dep ⟨f,ff,place⟩ := stretch_place Z card.1 wκ card oa (fun a ha => ((support a).mp ha).1) cnt eH inc
    have cover {i t l w} (it : Rd_entry_d i t h) (tw : KPair_d M t l w) : Bl_covers_d p w f := by
      obtain_dep ⟨l',_,w',hw',tw'⟩ := (terms t).mp (hh.bound_l it).2
      obtain_dep ⟨el,ew⟩ := kpair_injective_l M tw' tw
      subst l' w'
      obtain_dep ⟨_,_,fn⟩ := (words w).mp hw'
      intro a ha
      exact (ff.2.2 a ((support a).mpr ⟨useα fn ha,i,(hh.bound_l it).1,(uses i a).mpr ⟨t,l,w,it,tw,ha⟩⟩)).imp
        fun x hx => hx.2
    obtainₛ F₀, rF₀ := ⟪ranₛ(h)⟫ via fn0_function_l kp hh
    obtainₛ (point) g, gg, rg := ⟪t ∈ F₀ ↦ x ∈ X | ∃ l w, KPair_d(t, l, w) ∧ Ep_eval_d(ω, c, X, B, o, p, l, w, f, x)⟫ using I
    case value =>
      intro t ht
      obtain_dep ⟨i,it⟩ := (rF₀ t).mp ht
      obtain_dep ⟨l,hl,w,hw',tw⟩ := (terms t).mp (hh.bound_l it).2
      obtain_dep ⟨n,hn,fn⟩ := (words w).mp hw'
      obtain_dep ⟨x, hx, ev⟩ := bl_eval_exists_l Z abc subB weak hl fn hn ff subH (cover it tw)
      refine ⟨x, hx, ⟨l,w,tw,ev⟩, ?_⟩
      intro y hy
      obtain_dep ⟨l',w',tw',hy⟩ := hy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tw' tw
      exact Ep_eval_d.unique_l Z ev hy
    have hf₀ : M.IsSetFunctionFromTo I h ω F₀ :=
      ⟨(fn0_function_l kp hh).1,(fn0_function_l kp hh).2.1,fun i hi =>
        (hh.2.1 i hi).imp fun t ht => ⟨(rF₀ t).mpr ⟨i,ht.2⟩,ht.2⟩⟩
    obtainₛ q, qf, qread := ⟪g ∘ h⟫ via hf₀, gg
    obtain_dep ⟨P,wp,readP⟩ := wf_membership_l Z X
    refine_balance [wf_no_desc_l Z, fn0_of_function_l]
    intro i j x y ij ix jy
    obtain_dep ⟨_,a,ia,ax⟩ := (qread i x).mp ix
    obtain_dep ⟨_,b,jb,by'⟩ := (qread j y).mp jy
    obtain_dep ⟨l,w,k,v,bw,av,br⟩ := ((edge b a).mp (desc i j a b ij ia jb)).2.2
    obtain_dep ⟨l',w',bw',hy⟩ := ((rg b y).mp by').2
    obtain_dep ⟨k',v',av',hx⟩ := ((rg a x).mp ax).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bw' bw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M av' av
    exact (readP y x).mpr ⟨qf.output_mem_of_pairMember jy,qf.output_mem_of_pairMember ix,
      br f place (cover jb bw) (cover ia av) y x hy hx⟩
  obtain_dep ⟨Y,k,kf,kr,_,tr⟩ := wc_collapse_l (ZF.modelsKP Z) (ZF.separates_l Z) wf
  obtain_dep ⟨β,v,ob,vf,_,read⟩ := ZF.rk_image_l I Z tr
  obtainₛ g, gf, values := ⟪v ∘ k⟫ via (fn0_function_l kp kf), vf
  refine_pack ⟨A,W,F,R,β,g,abc,words,terms,edge,ob,fn0_of_function_l kp gf,?_⟩
  intro a b x y ab ax by'
  obtain_dep ⟨aF,u,au,ux⟩ := (values a x).mp ax
  obtain_dep ⟨_,v,bv,vy⟩ := (values b y).mp by'
  exact ZF.rk_member_l I Z ((read u x).mp ux).2 ((read v y).mp vy).2
    (((kr.2 b v bv).2.2 u).mpr ⟨a,aF,ab,au⟩)

theoremₛ stretch_blueprint_rank {ω α B H κ e c X R C S T D K J Δ Cf Q S₀ P Tf A Ff}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ)
    (above : M.mem ω κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (subB : M.MemberSubset B X) (subH : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H) :
    ∃ β, M.IsOrdinal β ∧ ∃ r : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T → {x // M.mem x β},
      ∀ s t, Bp_mem_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t → M.mem (r s).val (r t).val := by
  classical
  let kp := ZF.modelsKP Z
  obtainₛ B₀, hB₀ := ⟪B ∪ {B}⟫
  have b₀ := (hB₀ B).mpr (Or.inr rfl)
  have bb : M.MemberSubset B B₀ := fun x hx => (hB₀ x).mpr (Or.inl hx)
  have bx : M.MemberSubset B₀ X := fun x hx => ((hB₀ x).mp hx).elim (subB x) (fun h => h.symm ▸ weak.point)
  obtain_dep ⟨_,o,p,abc,_,_⟩ := ep_alphabet_l Z (B := B) hw
  obtain_dep ⟨A,W,F,V,β,f,alpha,words,terms,edges,ob,fn,down⟩ :=
    stretch_edge_rank Z hw dc card above oa en inc bx subH weak abc.distinct
  let JP := kp_pair_l kp
  have repr (s : Bp_term_m JP ω B α T) :
      ∃ a l w, M.mem a F ∧ KPair_d M a l w ∧ Bl_code_d Z o p l w s :=
    bl_code_l Z hw oa weak alpha b₀ bb words terms s
  let a s := Classical.choose (repr s)
  have inside s := (Classical.choose_spec (repr s)).elim fun _ h => h.elim fun _ h => h.1
  let r s : {x // M.mem x β} := ⟨Classical.choose (fn.2.1 (a s) (inside s)),
    (Classical.choose_spec (fn.2.1 (a s) (inside s))).1⟩
  have value s : Rd_entry_d (a s) (r s).val f := (Classical.choose_spec (fn.2.1 (a s) (inside s))).2
  refine ⟨β,ob,r,fun s t h => ?_⟩
  obtain_dep ⟨l,w,hs,as,cs⟩ := Classical.choose_spec (repr s)
  obtain_dep ⟨k,v,ht,bt,ct⟩ := Classical.choose_spec (repr t)
  have edge := (edges (a s) (a t)).mpr ⟨hs,ht,
    bl_code_edge_l Z hw card.1 oa source tr weak subB subH cap family bp ind abc.distinct as bt cs ct h⟩
  balance [down, value]


#print axioms stretch_blueprint_rank
end UltimateL.Intro.RankMarker.SteelCaseTwo
