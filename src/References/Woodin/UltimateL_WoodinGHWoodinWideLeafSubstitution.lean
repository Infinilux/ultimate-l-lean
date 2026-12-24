import YesMetaZFC.SetTheory.Descriptive.Borel.Pullback
import UltimateL_WoodinGHWoodinWideCode

/-! Arbitrary-alphabet leaf substitutions for genuine ∞-Borel codes.
The two graph lemmas adapt the pinned YesMetaZFC Borel/Pullback
implementation (Apache-2.0, YesMetaZFC contributors): the argument
does not require the word alphabet of the Boolean tree to be ω.
Basic labels remain natural-word cylinders. -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ gh_wide_step_prefix_l (hZF : M.Models ZF) {ω κ A a b t} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω κ A) (ha : M.mem a A) (hb : M.mem b A) (ht : M.mem t A)
    (hab : Step_d I ω a b) (htb : M.MemberSubset t b) : M.MemberSubset t a ∨ t = b := by
  obtain_dep ⟨n, hn, ha⟩ := (hA a).mp ha
  obtain_dep ⟨m, hm, hb⟩ := (hA b).mp hb
  obtain_dep ⟨l, hl, ht⟩ := (hA t).mp ht
  obtain_dep ⟨hs, hab⟩ := (tree_step_iff_l I hZF hω hn hm ha hb).mp hab
  have hle : M.MemberSubset l m := fun i hi => by
    obtain_dep ⟨v, _, hv⟩ := ht.2.2 i hi
    exact hb.input_mem_of_pairMember (hv.elim fun p hp => ⟨p, hp.1, htb p hp.2⟩)
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).compare_eq_l hZF.1 hl hm with e | e | e
  · subst l
    exact Or.inr (((ds_restrict_iff_l I ht hb.1).mpr htb).eq hZF.1
      ((ds_restrict_iff_l I hb hb.1).mpr (fun _ => id)))
  · have hln : M.MemberSubset l n := by
      rcases (hs l).mp e with e | e
      · exact ((hω.isOrdinal (ZF.modelsKP hZF)).mem hn).transitive l e
      · exact fun i hi => (e i).mp hi
    exact Or.inl (ds_prefix_mono_l I ht ha.1 ((ds_restrict_iff_l I ht hb.1).mpr htb)
      ((ds_restrict_iff_l I ha hb.1).mpr hab) hln)
  · exact ((hω.isOrdinal (ZF.modelsKP hZF)).mem hm).wellOrder.linear.irrefl m (hle m e) (hle m e) |>.elim

theoremₛ gh_wide_blext_valid_l (hZF) {ω κ A S T R N F U Q G} (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (hc : Btree_d I ω A S T R N F) (h : Blext_d I ω A S T F U Q G) : Btree_d I ω A S U Q N G := by
  classical
  have old a (ha : M.mem a T) : M.mem a U := (h.nodes a).mpr (Or.inl ha)
  have tree : Tree_d A U := by
    refine ⟨fun a ha => ((h.nodes a).mp ha).elim (hc.tree.1 a)
      (fun ⟨s, hs⟩ => (h.bound a s hs).1), ?_⟩
    intro b hb t ht htb
    rcases (h.nodes b).mp hb with hb | ⟨s, hb⟩
    · balance [old, hc.tree.2]
    · obtain_dep ⟨a, v, ha, hab⟩ := h.parent b s hb
      rcases gh_wide_step_prefix_l I hZF hω hA (hc.tree.1 a (hc.leaf a v ha).1) (h.bound b s hb).1 ht hab htb with hta | e
      · exact old t (hc.tree.2 a (hc.leaf a v ha).1 t ht hta)
      · exact e.symm ▸ (h.nodes b).mpr (Or.inr ⟨s, hb⟩)
  have wf : Wf_rel_d U Q := by
    intro Y hY hn
    by_cases hnw : ∃ a s, M.mem a Y ∧ M.PairMember I a s G
    · obtain_dep ⟨a, s, ha, hs⟩ := hnw
      exact ⟨a, ha, fun b hb => blext_terminal_l I hZF.1 hc h hs b (hY b hb)⟩
    · have sub : M.MemberSubset Y T := fun a ha => ((h.nodes a).mp (hY a ha)).elim id
        (fun ⟨s, hs⟩ => (hnw ⟨a, s, ha, hs⟩).elim)
      obtain_dep ⟨a, ha, hm⟩ := hc.wf Y sub hn
      exact ⟨a, ha, fun b hb hr => hm b hb ((hc.edges.2 a b).mpr
        ⟨sub a ha, sub b hb, ((h.edges.2 a b).mp hr).2.2⟩)⟩
  obtain_dep ⟨z, hz, hzT⟩ := hc.root
  refine_pack ⟨tree, h.edges, wf, ⟨z, hz, old z hzT⟩, fun a ha => old a (hc.neg_sub a ha), h.labels, ?_, ?_⟩
  · intro a s ha
    exact ⟨(h.nodes a).mpr (Or.inr ⟨s, ha⟩), (h.bound a s ha).2,
      fun hn => blext_new_l I hc h ha (hc.neg_sub a hn), blext_terminal_l I hZF.1 hc h ha⟩
  · intro a ha
    have hn : ¬ ∃ s, M.PairMember I a s F := fun ⟨s, hs⟩ => (hc.leaf a s hs).2.2.1 ha
    have edges b : Rd_entry_d b a Q ↔ Rd_entry_d b a R :=
      (blext_child_l I hc h (hc.neg_sub a ha)).trans ⟨fun hr => hr.elim id (fun ⟨hab, s, hs⟩ => by
        obtain_dep ⟨p, t, hp, hpb⟩ := h.parent b s hs
        exact (hn ⟨t, step_parent_l I hZF.1 hpb hab ▸ hp⟩).elim), Or.inl⟩
    obtain_dep ⟨b, hb, hr, hu⟩ := hc.neg a ha
    exact ⟨b, old b hb, (edges b).mpr hr, fun c _ hca => hu c ((hc.edges.2 a c).mp ((edges c).mp hca)).2.1 ((edges c).mp hca)⟩



/-- The relation C maps each old basic leaf to the family of cylinders
whose union is its desired inverse image. E enumerates the (countable)
basic labels into the possibly uncountable node alphabet. -/
set_predicate GhWideLeafTag / ghWideLeafTag_m (ω A S E C F b t) in M using I :=
  ⟪b ∈ A ∧ t ∈ S ∧ (∃ a s i, Formula.satisfies_orderedPairMem_iff(a,s,F) ∧
    Formula.satisfies_orderedPairMem_iff(t,i,E) ∧ rd_entry0_sat_l(s,t,C) ∧
    fseq_end_sat_l(ω,b,a,i))⟫

set_predicate GhWideLeafExt / ghWideLeafExt_m (ω A S E C T F U Q G) in M using I :=
  ⟪(∀ a, a ∈ U ↔ a ∈ T ∨ ∃ s, GhWideLeafTag(ω,A,S,E,C,F,a,s)) ∧
    edge_sat_l(ω,U,Q) ∧ Formula.satisfies_isRelation_iff(G) ∧
    (∀ a s, Formula.satisfies_orderedPairMem_iff(a,s,G) ↔ GhWideLeafTag(ω,A,S,E,C,F,a,s))⟫

theoremₛ gh_wide_leaf_ext_exists (hZF : M.Models ZF) {ω A S E C T F}
    (hT : M.MemberSubset T A) : ∃ U Q G, GhWideLeafExt I ω A S E C T F U Q G := by
  obtainₛ W,w := ⟪A ∪ S⟫
  obtainₛ G,hG,hg := ⟪a,s ∈ W | GhWideLeafTag(ω,A,S,E,C,F,a,s)⟫ using I
  have labels a s : M.PairMember I a s G ↔ GhWideLeafTag I ω A S E C F a s :=
    (hg a s).trans ⟨fun h => h.2.2,fun h => ⟨(w a).mpr (.inl h.1),(w s).mpr (.inr h.2.1),h⟩⟩
  obtainₛ U,hU := ⟪a ∈ A | a ∈ T ∨ ∃ s, GhWideLeafTag(ω,A,S,E,C,F,a,s)⟫ using I
  have nodes a : M.mem a U ↔ M.mem a T ∨ ∃ s, GhWideLeafTag I ω A S E C F a s :=
    (hU a).trans ⟨And.right,fun h => ⟨h.elim (hT a) (fun ⟨_,h⟩ => h.1),h⟩⟩
  obtain ⟨Q,q⟩ := tree_edges_l I hZF ω U
  exact ⟨U,Q,G,nodes,q,hG.1,labels⟩

theoremₛ gh_wide_leaf_ext_blext (hE : Extensional M) {ω κ A S E C T F U Q G}
    (he : M.IsSetInjectionFromTo I E S κ) (h : GhWideLeafExt I ω A S E C T F U Q G) :
    Blext_d I ω A S T F U Q G := by
  refine ⟨fun a => (h.1 a).trans (or_congr Iff.rfl (exists_congr fun s => (h.2.2.2 a s).symm)),
    h.2.1,⟨h.2.2.1,?_⟩,?_,?_⟩
  · intro b t u ht hu
    obtain ⟨_,_,a,s,i,_,hit,_,hb⟩ := (h.2.2.2 b t).mp ht
    obtain ⟨_,_,a',s',j,_,hiu,_,hb'⟩ := (h.2.2.2 b u).mp hu
    exact he.2 t u i hit ((fseq_end_unique_l I hE hb' hb).2 ▸ hiu)
  · intro b t ht
    have ht := (h.2.2.2 b t).mp ht
    exact ⟨ht.1,ht.2.1⟩
  · intro b t ht
    obtain ⟨_,_,a,s,i,as,_,_,ab⟩ := (h.2.2.2 b t).mp ht
    exact ⟨a,s,as,i,ab⟩

/-- The actual substituted syntax is constructed inside the model;
no semantic class of arbitrary external subsets is used. -/
set_predicate GhWideSubst / ghWideSubst_m (ω A S E C c d) in M using I :=
  ⟪∃ T R N F U Q G, bpack_sat_l(c,T,R,N,F) ∧ bpack_sat_l(d,U,Q,N,G) ∧
    GhWideLeafExt(ω,A,S,E,C,T,F,U,Q,G)⟫

theoremₛ gh_wide_subst_exists (hZF : M.Models ZF) {ω κ A S E C c}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω κ A)
    (he : M.IsSetInjectionFromTo I E S κ) (hc : Bcode_d I ω A S c) :
    ∃ d, GhWideSubst I ω A S E C c d ∧ Bcode_d I ω A S d := by
  obtain ⟨T,R,N,F,hp,hc⟩ := hc
  obtain ⟨U,Q,G,ext⟩ := gh_wide_leaf_ext_exists I hZF (E:=E) (C:=C) (F:=F) (S:=S) hc.tree.1
  obtain ⟨d,hd⟩ := bpack_exists_l I U Q N G
  exact ⟨d,⟨T,R,N,F,U,Q,G,hp,hd,ext⟩,U,Q,N,G,hd,
    gh_wide_blext_valid_l I hZF hw space hc (gh_wide_leaf_ext_blext I hZF.1 he ext)⟩

theoremₛ gh_wide_leaf_ext_agree (hZF : M.Models ZF) {ω κ A S E C T R N F U Q G x y V W}
    (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (he : M.IsSetInjectionFromTo I E S κ)
    (cover : ∀ s, M.mem s S → (M.MemberSubset s y ↔ ∃ t, M.mem t S ∧ Rd_entry_d s t C ∧ M.MemberSubset t x))
    (hc : Btree_d I ω A S T R N F)
    (h : GhWideLeafExt I ω A S E C T F U Q G) (hv : Bsem_d I T R N F y V) (hw : Bsem_d I U Q N G x W) :
    ∀ a, M.mem a T → (M.mem a V ↔ M.mem a W) := by
  classical
  have ext := gh_wide_leaf_ext_blext I hZF.1 he h
  have code := gh_wide_blext_valid_l I hZF hω hA hc ext
  have old a (ha : M.mem a T) : M.mem a U := (ext.nodes a).mpr (Or.inl ha)
  have no_new a (ha : M.mem a T) : ¬ ∃ s, M.PairMember I a s G :=
    fun ⟨s, hs⟩ => blext_new_l I hc ext hs ha
  have leaf b t (ht : M.PairMember I b t G) : M.mem b W ↔ M.MemberSubset t x :=
    bsem_leaf_l I hw code.leaf_fn (code.leaf b t ht).1 (code.leaf b t ht).2.2.1 ht
  let ρ : Env M 2 := (⟨fun _ => V, fun _ => V⟩ : Env M 1).push W
  let φ : UnarySchema 2 := { code := closedₛ .iff (.mem .newest (.bound 2)) (.mem .newest (.bound 1)) }
  have hp a : φ.denote ρ a ↔ (M.mem a V ↔ M.mem a W) := by
    simp only [φ, schema_eval, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]; rfl
  have all := wf_rel_ind_l hZF hc.wf φ ρ (fun a ha ih => (hp a).mpr (by
    by_cases hl : ∃ s, M.PairMember I a s F
    · obtain_dep ⟨s, hs⟩ := hl
      have hs' := hc.leaf a s hs
      refine (bsem_leaf_l I hv hc.leaf_fn ha hs'.2.2.1 hs).trans
        ((?_ : M.MemberSubset s y ↔ ∃ b, M.mem b U ∧ Rd_entry_d b a Q ∧ M.mem b W).trans
          (bsem_union_l I hw (old a ha) hs'.2.2.1 (no_new a ha)).symm)
      constructor
      · intro hsy
        obtain ⟨t, ht, cov, htx⟩ := (cover s hs'.2.1).mp hsy
        obtain_dep ⟨i, hi, hit⟩ := he.1.2.2 t ht
        obtain_dep ⟨n, hn, haF⟩ := (hA a).mp (hc.tree.1 a ha)
        obtain_dep ⟨m, b, hm, hbF, hb⟩ := ZF.fseq_end_exists_l I hZF hω hn haF hi
        have hbg := (h.2.2.2 b t).mpr ⟨(hA b).mpr ⟨m, hm, hbF⟩, ht, a, s, i, hs, hit, cov, hb⟩
        have hbU := (ext.nodes b).mpr (Or.inr ⟨t, hbg⟩)
        exact ⟨b, hbU, (ext.edges.2 a b).mpr ⟨old a ha, hbU, i, hb⟩, (leaf b t hbg).mpr htx⟩
      · rintro ⟨b, _, hba, hbW⟩
        rcases (blext_child_l I hc ext ha).mp hba with hbR | ⟨hab, t, hbt⟩
        · exact (hs'.2.2.2 b ((hc.edges.2 a b).mp hbR).2.1 hbR).elim
        · obtain_dep ⟨_, _, a', s', i, ha', _, cov, hb⟩ := (h.2.2.2 b t).mp hbt
          have e := step_parent_l I hZF.1 (show Step_d I ω a' b from ⟨i, hb⟩) hab
          subst a'
          have e := hc.leaf_fn.2 a s' s ha' hs
          exact (cover s hs'.2.1).mpr ⟨t,(ext.bound b t hbt).2,e ▸ cov,(leaf b t hbt).mp hbW⟩
    · have edges b : Rd_entry_d b a Q ↔ Rd_entry_d b a R :=
        (blext_child_l I hc ext ha).trans ⟨fun hr => hr.elim id (fun ⟨hab, s, hs⟩ => by
          obtain_dep ⟨p, t, hp, hpb⟩ := ext.parent b s hs
          exact (hl ⟨t, step_parent_l I hZF.1 hpb hab ▸ hp⟩).elim), Or.inl⟩
      have children : (∃ b, M.mem b T ∧ Rd_entry_d b a R ∧ M.mem b V) ↔
          ∃ b, M.mem b U ∧ Rd_entry_d b a Q ∧ M.mem b W := by
        constructor
        · rintro ⟨b, hb, hr, hv⟩
          exact ⟨b, old b hb, (edges b).mpr hr, ((hp b).mp (ih b hb hr)).mp hv⟩
        · rintro ⟨b, _, hr, hw⟩
          have hr := (edges b).mp hr
          have hb := ((hc.edges.2 a b).mp hr).2.1
          exact ⟨b, hb, hr, ((hp b).mp (ih b hb hr)).mpr hw⟩
      have nlit : ¬ Blit_d I F y a := fun ⟨s, hs, _⟩ => hl ⟨s, hs⟩
      have nlit' : ¬ Blit_d I G x a := fun ⟨s, hs, _⟩ => no_new a ha ⟨s, hs⟩
      rw [bsem_node_l I hv ha, bsem_node_l I hw (old a ha)]
      simp only [nlit, nlit', false_or, Buni_d, hl, no_new a ha, not_false_eq_true, and_true, children]))
  exact fun a ha => (hp a).mp (all a ha)


theoremₛ gh_wide_subst_correct (hZF : M.Models ZF) {ω κ A S E C c d x y}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω κ A)
    (he : M.IsSetInjectionFromTo I E S κ)
    (cover : ∀ s, M.mem s S → (M.MemberSubset s y ↔ ∃ t, M.mem t S ∧ Rd_entry_d s t C ∧ M.MemberSubset t x))
    (hc : Bcode_d I ω A S c) (sub : GhWideSubst I ω A S E C c d) :
    Bsat_d I ω A S d x ↔ Bsat_d I ω A S c y := by
  obtain ⟨T,R,N,F,U,Q,G,hp,hq,h⟩ := sub
  obtain ⟨T',R',N',F',hp',hc⟩ := hc
  obtain ⟨eT,eR,eN,eF⟩ := bpack_unique_l I hp' hp
  subst T' R' N' F'
  have hd := gh_wide_blext_valid_l I hZF hw space hc (gh_wide_leaf_ext_blext I hZF.1 he h)
  obtain ⟨V,hv,_⟩ := bsem_exists_unique_l I hZF hc.wf N F y
  obtain ⟨W,ht,_⟩ := bsem_exists_unique_l I hZF hd.wf N G x
  obtain ⟨z,hz,hzT⟩ := hc.root
  exact (bsat_root_l I hZF hq hd ht hz).trans
    ((gh_wide_leaf_ext_agree I hZF hw space he cover hc h hv ht z hzT).symm.trans
      (bsat_root_l I hZF hp hc hv hz).symm)

#print axioms gh_wide_step_prefix_l
#print axioms gh_wide_blext_valid_l
#print axioms gh_wide_subst_exists
#print axioms gh_wide_subst_correct
end YesMetaZFC.SetTheory.Descriptive
