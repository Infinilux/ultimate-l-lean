import UltimateL_WoodinSteelActualPositiveWindow
/-! The full moved height iκ is allowed as seed support, not merely a
smaller covered rank. Native ZFC and the actual ω-closure recover the
entire ambient set of sequences. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem steel_full_native_seed_spaces {w κ L X R A V Y S B i κ' H D : M.Domain}
    (hw : M.IsOmega w) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') (hy : M.mem H Y)
    (space : Fseq_space_d I w H D) : M.MemberSubset D Y ∧ ∃ G, M.IsFunctionSpace I G w H ∧ M.mem G Y := by
  let ne : Nonempty {v // M.mem v Y} := ⟨⟨w,strong.omega_mem⟩⟩
  let C := rt_model_l Y ne
  let ω : C.Domain := ⟨w,strong.omega_mem⟩
  let h : C.Domain := ⟨H,hy⟩
  obtain ⟨_,_,_,dm,_,_,md⟩ := strong.models
  let Z₁ := ZFC.models_zf_l (md.membership_l I Z hw dm ne)
  let K₁ := ZF.modelsKP Z₁
  let J := kp_pair_l K₁
  let e : FullMap C M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,
    fun a y => ⟨fun h => ⟨⟨y,strong.transitive a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  have wn := rt_omega_l strong.transitive ne Z.1 ω hw
  constructor
  · intro a ad
    obtain ⟨n,nw,fn⟩ := (space a).mp ad
    obtain ⟨_,a',_,_,_,eq⟩ := image_finite_function_pull_l Z₁ Z e.map e.inj e.full (ω:=ω) (A:=h) wn hw nw fn
    exact eq ▸ a'.property
  · obtain ⟨G,sg⟩ := ZF.exists_functionSpace Z₁ J ω h
    refine ⟨G.val,fun f => ⟨fun fG => ?_,fun ff => ?_⟩,G.property⟩
    · let f₁ : C.Domain := ⟨f,strong.transitive G.val G.property f fG⟩
      exact fn0_function_l (ZF.modelsKP Z) ((rt_fn_l strong.transitive ne Z.1 ω h f₁).mp
        (fn0_of_function_l K₁ ((sg f₁).mp fG)))
    · obtain ⟨fY,_,_,_⟩ := (sc_omega_closed_mem_l (ZF.modelsKP Z) hw strong.transitive dm strong.omega_mem).mp
        strong.closed f ((fn0_of_function_l (ZF.modelsKP Z) ff).mono_target_l (strong.transitive.memberSubset hy))
      let f₁ : C.Domain := ⟨f,fY⟩
      exact (sg f₁).mpr (fn0_function_l K₁ ((rt_fn_l strong.transitive ne Z.1 ω h f₁).mpr
        (fn0_of_function_l (ZF.modelsKP Z) ff)))

set_predicate WordSection / wordSection_m (n P Q T s D E) in M :=
  ⟪Rq_words_d(n,P,D) ∧ Td_tag_section_d(n,Q,D,T,s,E)⟫

include Z in
/-- A finite node of i(T*) itself supplies concentration of the source
section in its actual seed measure. This includes seeds of *all* heights
below iκ, with no extra tag agreement above the original strength. -/
theorem steel_moved_tree_node_concentrates {w δ κ L X R A V Y S B i κ' D F Q Q' T T' n s a U b : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (iQ : Rd_entry_d Q Q' i) (iT : Rd_entry_d T T' i)
    (space : Fseq_space_d I w κ' D) (family : Es_family_d I i κ κ' D F)
    (nw : M.mem n w) (fs : Fn0_d n w s) (fa : Fn0_d n κ' a) (aU : Rd_entry_d a U F)
    (fb : Fn0_d n Q' b) (bt : M.mem b T') (zz : Td_zip_d s a b) :
    ∃ X₀ E, Rq_words_d n κ X₀ ∧ M.mem E U ∧ Td_tag_section_d n Q X₀ T s E := by
  let tr := v_transitive_l I rank
  let ty := strong.transitive
  let emb := strong.embedding
  let crit := strong.critical
  have wκ := ed_critical_omega_l I Z hw emb tr ty crit
  have iw := crit.fixed w wκ
  have inn := crit.fixed n (crit.ordinal.transitive w wκ n nw)
  have is₀ := ed_small_function_fixed_l I Z hw rank lim emb ty crit (crit.ordinal.transitive w wκ n nw) wκ fs
  obtain ⟨_,_,sm,dm,em,src,tgt⟩ := strong.models
  let fn := em.1.1
  let nx : Nonempty {v // M.mem v X} := ⟨⟨w,fn.input_mem_of_pairMember iw⟩⟩
  let ny : Nonempty {v // M.mem v Y} := ⟨⟨w,strong.omega_mem⟩⟩
  let C₀ := rt_model_l X nx
  let C₁ := rt_model_l Y ny
  let Z₀ := ZFC.models_zf_l (src.membership_l I Z hw sm nx)
  let Z₁ := ZFC.models_zf_l (tgt.membership_l I Z hw dm ny)
  let K₀ := ZF.modelsKP Z₀
  let K₁ := ZF.modelsKP Z₁
  let incl {D₀ : M.Domain} (ne : Nonempty {v // M.mem v D₀}) (trans : M.TransitiveSet D₀) :
      FullMap (rt_model_l D₀ ne) M :=
    ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y =>
      ⟨fun h => ⟨⟨y,trans a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  let a₀ {p q : M.Domain} (pq : Rd_entry_d p q i) : C₀.Domain := ⟨p,fn.input_mem_of_pairMember pq⟩
  let a₁ {p q : M.Domain} (pq : Rd_entry_d p q i) : C₁.Domain := ⟨q,fn.output_mem_of_pairMember pq⟩
  let wn := rt_omega_l tr nx Z.1 (a₀ iw) hw
  let wn' := rt_omega_l ty ny Z.1 (a₁ iw) hw
  obtain ⟨X₀,ws⟩ := ZF.exists_functionSpace Z₀ (kp_pair_l K₀) (a₀ inn) (a₀ crit.image)
  obtain ⟨E,sec⟩ := rq_tag_section_l Z₀ (a₀ inn) (a₀ iQ) X₀ (a₀ iT) (a₀ is₀)
  obtain ⟨X₁,_,ix⟩ := fn.2.2 X₀.val X₀.property
  obtain ⟨E₁,_,ie⟩ := fn.2.2 E.val E.property
  let pair {C : Structure.{u}} (x : Fin 7 → C.Domain) : Env C 7 := ⟨x,fun _ => x 0⟩
  let ξ := pair (C:=C₀) (Fin.cases (a₀ inn) (Fin.cases (a₀ crit.image) (Fin.cases (a₀ iQ)
    (Fin.cases (a₀ iT) (Fin.cases (a₀ is₀) (Fin.cases X₀ (fun _ => E)))))))
  let η := pair (C:=C₁) (Fin.cases (a₁ inn) (Fin.cases (a₁ crit.image) (Fin.cases (a₁ iQ)
    (Fin.cases (a₁ iT) (Fin.cases (a₁ is₀) (Fin.cases (a₁ ix) (fun _ => a₁ ie)))))))
  let φ : Formula 1 7 := wordSection_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have elt := spred_source_l I Z hw emb nx ny φ (wordSection_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
    ξ η (Fin.cases inn (Fin.cases crit.image (Fin.cases iQ (Fin.cases iT (Fin.cases is₀ (Fin.cases ix (fun _ => ie)))))))
  have xx := (rq_words_l Z₀).mpr ws
  have sat := (wordSection_sat_l Z₀.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr ⟨xx,sec⟩
  have out := (wordSection_sat_l Z₁.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp (elt.mp sat)
  let d₀ := incl nx tr
  let d₁ := incl ny ty
  let fs₀ := (rt_fn_l tr nx Z.1 (a₀ inn) (a₀ iw) (a₀ is₀)).mpr fs
  let fs₁ := (rt_fn_l ty ny Z.1 (a₁ inn) (a₁ iw) (a₁ is₀)).mpr fs
  have xw := rq_words_image_l Z₀ Z d₀.map d₀.inj d₀.full (ω:=a₀ iw) (n:=a₀ inn) wn hw nw xx
  have source := rq_tag_section_image_l Z₀ Z d₀.map d₀.inj d₀.full (fn0_function_l K₀ fs₀).1.1 xx sec
  have target := rq_tag_section_image_l Z₁ Z d₁.map d₁.inj d₁.full (fn0_function_l K₁ fs₁).1.1 out.1 out.2
  have sp := steel_full_native_seed_spaces Z hw strong (fn.output_mem_of_pairMember crit.image) space
  have ad := es_seed_l I Z hw emb tr ty inn crit.image ix xw (fun _ h => h)
    (sp.1 a ((space a).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP Z) fa⟩)) fa
  obtain ⟨_,m,D₁,fm,ws',filter⟩ := (family.2.2 a U).mp aU
  have mn := fm.domain_eq_l Z.1 fa
  subst m
  have same := Z.1.eq_of_same_members D₁ X₀.val (fun v => (ws' v).trans (xw v).symm)
  subst D₁
  have eD : M.MemberSubset E.val X₀.val := fun v ve => ((source v).mp ve).1
  exact ⟨X₀.val,E.val,xw,(ed_filter_member_l I fn.1 filter eD ie).mpr ((target a).mpr ⟨ad,b,bt,fb,zz⟩),source⟩

#print axioms steel_moved_tree_node_concentrates
#print axioms steel_full_native_seed_spaces
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
