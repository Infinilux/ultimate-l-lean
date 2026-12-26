import YesMetaZFC.SetTheory.Descriptive.Borel.Relabel

/-! Extend YesMetaZFC's verified Borel-code grafting proof from a
natural-number index family to an arbitrary set/ordinal alphabet.
All old code nodes are in the same finite-sequence universe; the
new first coordinate uses the actual arbitrary index. This is
ordinary ∞-Borel closure under a native wellordered union, not a
claim about finite or countable real projections. -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate GhWideBfam / ghWideBfam_m (ω κ A S H) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ (∀ i c, Formula.satisfies_orderedPairMem_iff(i, c, H) → i ∈ κ ∧
    Bcode_d(ω, A, S, c))⟫

set_option maxHeartbeats 1000000

theoremₛ gh_wide_bsub_valid_l {ω κ A S H i T R N F} (hH : GhWideBfam I ω κ A S H) (h : Bsub_d I H i T R N F) :
    M.mem i κ ∧ Btree_d I ω A S T R N F := by
  obtain_dep ⟨c, hi, hp⟩ := h
  obtain_dep ⟨hiω, T', R', N', F', hp', hc⟩ := hH.2 i c hi
  obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := bpack_unique_l I hp hp'
  exact ⟨hiω, hc⟩

theoremₛ gh_wide_bshift_type_l (hZF : M.Models ZF) {ω κ A S z H t s N F} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z) (hH : GhWideBfam I ω κ A S H)
    (h : Bshift_d I z H t s N F) : M.mem t A ∧ t ≠ z := by
  obtain_dep ⟨i, T, R, hc, hs, ht⟩ := h
  obtain_dep ⟨hi, hc⟩ := gh_wide_bsub_valid_l I hH hc
  obtain_dep ⟨n, hn, hs⟩ := (hA s).mp (hc.tree.1 s hs)
  obtain_dep ⟨k, hk, _, ht'⟩ := cons_type_l I hZF hω hz hi hn hs ht
  exact ⟨(hA t).mpr ⟨k, hk, ht'⟩, cons_ne_empty_l I hz ht⟩

theoremₛ gh_wide_bshift_unique_l (hZF) {ω κ A S z H t s N F s' N' F'} (hω hA hz) (hH : GhWideBfam I ω κ A S H)
    (h) (k : Bshift_d I z H t s' N' F') : s = s' ∧ N = N' ∧ F = F' := by
  obtain_dep ⟨i, T, R, hc, hs, ht⟩ := h
  obtain_dep ⟨j, T', R', hc', hs', ht'⟩ := k
  obtain_dep ⟨n, hn, hsf⟩ := (hA s).mp ((gh_wide_bsub_valid_l I hH hc).2.tree.1 s hs)
  obtain_dep ⟨m, hm, hsf'⟩ := (hA s').mp ((gh_wide_bsub_valid_l I hH hc').2.tree.1 s' hs')
  obtain ⟨rfl, es⟩ := cons_injective_l I hZF hω hz hn hm hsf hsf' ht ht'
  have e := bsub_unique_l I hH.1 hc hc'
  exact ⟨es, e.2.2.1, e.2.2.2⟩

theoremₛ gh_wide_bgraft_exists_l (hZF) {ω κ A S z H} (hω hA hz) (hzω : M.mem z ω)
    (hH : GhWideBfam I ω κ A S H) (E : M.Domain) : ∃ T R N F, Bgraft_d I ω z H E T R N F := by
  let ρ : Env M 3 := ((⟨fun _ => z, fun _ => z⟩ : Env M 1).push H).push E
  let θ : BinarySchema 3 := { code := closedₛ glab_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 1) .newest }
  have typed t : Gnode_d I z H t → M.mem t A := fun h => h.elim
    (fun e => e.symm ▸ (hA z).mpr ⟨z, hzω, ds_empty_fun_l I hz⟩)
    (fun ⟨_, _, _, h⟩ => (gh_wide_bshift_type_l I hZF hω hA hz hH h).1)
  obtainₛ T, hT' := ⟪t ∈ A | Gnode_d(z, H, t)⟫ using I
  have hT t : M.mem t T ↔ Gnode_d I z H t := (hT' t).trans ⟨And.right, fun h => ⟨typed t h, h⟩⟩
  obtainₛ N, hN' := ⟪t ∈ A | Gneg_d(z, H, E, t)⟫ using I
  have hN t : M.mem t N ↔ Gneg_d I z H E t := (hN' t).trans
      ⟨And.right, fun h => ⟨typed t (h.elim (fun h => Or.inl h.1) (fun ⟨s, N, F, h, _⟩ => Or.inr ⟨s, N, F, h⟩)), h⟩⟩
  obtainₛ W, hW := ⟪A ∪ S⟫
  obtain_dep ⟨F, hf, hF⟩ := ZF.exists_setRelationOn_of_denote hZF I θ ρ W
  obtain_dep ⟨R, hR⟩ := tree_edges_l I hZF ω T
  refine_pack ⟨T, R, N, F, hT, hR, hN, hf.1, fun t v => ?_⟩
  have hh : θ.denote ρ t v ↔ Glab_d I z H t v := readₛ glab_sat_l I hZF.1 _ _ _ _ _
  refine ((hF t v).trans (and_congr_right fun _ => and_congr_right fun _ => hh)).trans ⟨fun h => h.2.2, fun h => ?_⟩
  obtain_dep ⟨s, N, G, hs, hv⟩ := h
  obtain_dep ⟨i, U, Q, hc, hst, hcons⟩ := hs
  have hvS := (gh_wide_bsub_valid_l I hH hc).2.leaf s v hv |>.2.1
  have hs : Bshift_d I z H t s N G := ⟨i, U, Q, hc, hst, hcons⟩
  exact_pack ⟨(hW t).mpr (Or.inl (typed t (Or.inr ⟨s, N, G, hs⟩))), (hW v).mpr (Or.inr hvS), s, N, G, hs, hv⟩

theoremₛ gh_wide_bgraft_tree_l (hZF : M.Models ZF) {ω κ A S z H E T R N F} (hω : M.IsOmega ω)
    (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z) (hzω : M.mem z ω)
    (hH : GhWideBfam I ω κ A S H) (hG : Bgraft_d I ω z H E T R N F) : Tree_d A T := by
  have hzA := (hA z).mpr ⟨z, hzω, ds_empty_fun_l I hz⟩
  constructor
  · intro t ht
    exact ((hG.nodes t).mp ht).elim (fun e => e.symm ▸ hzA)
      (fun ⟨_, _, _, h⟩ => (gh_wide_bshift_type_l I hZF hω hA hz hH h).1)
  · intro t ht u hu hut
    apply (hG.nodes u).mpr
    rcases (hG.nodes t).mp ht with e | ⟨s, Q, G, i, U, V, hc, hs, ht⟩
    · exact Or.inl (hZF.1.eq_of_same_members u z (fun p => iff_of_false (fun hp => hz p (e ▸ hut p hp)) (hz p)))
    · rcases cons_cases_l I hZF hω hA hz hu with e | ⟨j, r, _, hr, hu⟩
      · exact Or.inl e
      · obtain_dep ⟨n, hn, hrf⟩ := (hA r).mp hr
        obtain_dep ⟨e, hrs⟩ := (cons_subset_l I hZF hω hz hn hrf hu ht).mp hut
        subst j
        have hrU := (gh_wide_bsub_valid_l I hH hc).2.tree.2 s hs r hr hrs
        exact Or.inr ⟨r, Q, G, i, U, V, hc, hrU, hu⟩

theoremₛ gh_wide_bsub_root_l (hE : Extensional M) {ω κ A S z H i T R N F}
    (hz hH) (hc : Bsub_d I H i T R N F) : M.mem z T := by
  obtain_dep ⟨e, he, het⟩ := (gh_wide_bsub_valid_l I hH hc).2.root
  exact hE.eq_of_same_members e z (fun p => iff_of_false (he p) (hz p)) ▸ het

theoremₛ gh_wide_bgraft_child_l (hZF) {ω κ A S z H E T R N F i U V Q G s t}
    (hω hA hz hH hG)
    (hc : Bsub_d I H i U V Q G) (hs : M.mem s U) (ht : Cons_d I z i s t) (v : M.Domain) :
    Rd_entry_d v t R ↔ ∃ r, M.mem r U ∧ Cons_d I z i r v ∧ Rd_entry_d r s V := by
  obtain_dep ⟨hi, hU⟩ := gh_wide_bsub_valid_l I hH hc
  obtain_dep ⟨n, hn, hsf⟩ := (hA s).mp (hU.tree.1 s hs)
  have htT := (hG.nodes t).mpr (Or.inr ⟨s, Q, G, i, U, V, hc, hs, ht⟩)
  constructor
  · intro hv
    obtain_dep ⟨_, hvT, htv⟩ := (hG.edges.2 t v).mp hv
    rcases (hG.nodes v).mp hvT with e | ⟨r, Q', G', j, U', V', hc', hr, hv⟩
    · exact (tree_step_not_empty_l I hz (e ▸ htv)).elim
    · obtain_dep ⟨hj, hU'⟩ := gh_wide_bsub_valid_l I hH hc'
      obtain_dep ⟨m, hm, hrf⟩ := (hA r).mp (hU'.tree.1 r hr)
      obtain_dep ⟨e, hsr⟩ := (cons_step_l I hZF hω hz hi hj hn hm hsf hrf ht hv).mp htv
      subst j
      obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := bsub_unique_l I hH.1 hc hc'
      exact ⟨r, hr, hv, (hU.edges.2 s r).mpr ⟨hs, hr, hsr⟩⟩
  · rintro ⟨r, hr, hv, hsr⟩
    obtain_dep ⟨m, hm, hrf⟩ := (hA r).mp (hU.tree.1 r hr)
    have hvT := (hG.nodes v).mpr (Or.inr ⟨r, Q, G, i, U, V, hc, hr, hv⟩)
    exact (hG.edges.2 t v).mpr ⟨htT, hvT, (cons_step_l I hZF hω hz hi hi hn hm hsf hrf ht hv).mpr
      ⟨rfl, ((hU.edges.2 s r).mp hsr).2.2⟩⟩

theoremₛ gh_wide_cons_root_l (hZF) {ω κ A z a s t} (hω)
    (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z) (hzω : M.mem z ω)
    (ha : M.mem a κ) (hs : M.mem s A) (ht : Cons_d I z a s t) : Step_d I ω z t ↔ s = z := by
  obtain_dep ⟨n, hn, hs⟩ := (hA s).mp hs
  obtain_dep ⟨k, hk, hkn, htf⟩ := cons_type_l I hZF hω hz ha hn hs ht
  rw [tree_step_iff_l I hZF hω hzω hk (ds_empty_fun_l I hz) htf]
  constructor
  · rintro ⟨hkz, _⟩
    have e := Structure.SuccessorOf.predecessor_eq hZF.1 ((hω.isOrdinal (ZF.modelsKP hZF)).mem hn) hkn hkz
    exact tree_empty_domain_l I hZF.1 hz (e ▸ hs)
  · intro e
    have en := hs.2.1.eq hZF.1 (e.symm ▸ (ds_empty_fun_l I (X := κ) hz).2.1)
    exact ⟨en.trans e ▸ hkn, fun p hp => (hz p hp).elim⟩


theoremₛ gh_wide_bgraft_root_child_l (hZF) ..
    (hω hA hz hzω hH hG v) :
    Rd_entry_d v z R ↔ ∃ i U V Q G, Bsub_d I H i U V Q G ∧ Cons_d I z i z v := by
  have hzT := (hG.nodes z).mpr (Or.inl rfl)
  constructor
  · intro hv
    obtain_dep ⟨_, hvT, hv⟩ := (hG.edges.2 z v).mp hv
    rcases (hG.nodes v).mp hvT with e | ⟨s, Q, G, i, U, V, hc, hs, ht⟩
    · exact (tree_step_not_empty_l I hz (e ▸ hv)).elim
    · obtain_dep ⟨hi, hU⟩ := gh_wide_bsub_valid_l I hH hc
      have e := (gh_wide_cons_root_l I hZF hω hA hz hzω hi (hU.tree.1 s hs) ht).mp hv
      exact_pack ⟨i, U, V, Q, G, hc, e ▸ ht⟩
  · rintro ⟨i, U, V, Q, G, hc, ht⟩
    obtain_dep ⟨hi, hU⟩ := gh_wide_bsub_valid_l I hH hc
    have hzU := gh_wide_bsub_root_l I hZF.1 hz hH hc
    have hvT := (hG.nodes v).mpr (Or.inr ⟨z, Q, G, i, U, V, hc, hzU, ht⟩)
    exact (hG.edges.2 z v).mpr ⟨hzT, hvT,
      (gh_wide_cons_root_l I hZF hω hA hz hzω hi (hU.tree.1 z hzU) ht).mpr rfl⟩

theoremₛ gh_wide_bgraft_negs_l (hZF) {ω κ A S z H E T R N F t s Q G}
    (hω hA hz hH hG)
    (h : Bshift_d I z H t s Q G) : M.mem t N ↔ M.mem s Q := by
  refine (hG.negs t).trans ⟨?_, fun hs => Or.inr ⟨s, Q, G, h, hs⟩⟩
  rintro (⟨e, _⟩ | ⟨s', Q', G', h', hs'⟩)
  · exact ((gh_wide_bshift_type_l I hZF hω hA hz hH h).2 e).elim
  · obtain ⟨rfl, rfl, rfl⟩ := gh_wide_bshift_unique_l I hZF hω hA hz hH h h'
    exact hs'

theoremₛ gh_wide_bgraft_labels_l (hZF : M.Models ZF) {ω κ A S z H E T R N F t s Q G}
    (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z)
    (hH : GhWideBfam I ω κ A S H) (hG : Bgraft_d I ω z H E T R N F)
    (h : Bshift_d I z H t s Q G) (v : M.Domain) : M.PairMember I t v F ↔ M.PairMember I s v G := by
  refine (hG.labels t v).trans ⟨?_, fun hs => ⟨s, Q, G, h, hs⟩⟩
  rintro ⟨s', Q', G', h', hs'⟩
  obtain ⟨rfl, rfl, rfl⟩ := gh_wide_bshift_unique_l I hZF hω hA hz hH h h'
  exact hs'

theoremₛ gh_wide_bgraft_root_l (hZF) ..
    (hω hA hz hH hG) :
    (M.mem z N ↔ M.mem z E) ∧ ¬ ∃ v, M.PairMember I z v F := by
  constructor
  · refine (hG.negs z).trans ⟨?_, fun h => Or.inl ⟨rfl, h⟩⟩
    rintro (⟨_, h⟩ | ⟨_, _, _, h, _⟩)
    · exact h
    · exact ((gh_wide_bshift_type_l I hZF hω hA hz hH h).2 rfl).elim
  · rintro ⟨v, hv⟩
    obtain_dep ⟨_, _, _, h, _⟩ := (hG.labels z v).mp hv
    exact (gh_wide_bshift_type_l I hZF hω hA hz hH h).2 rfl

theoremₛ gh_wide_bgraft_wf_l (hZF : M.Models ZF) {ω κ A S z H E T R N F}
    (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z)
    (hH : GhWideBfam I ω κ A S H) (hG : Bgraft_d I ω z H E T R N F) : Wf_rel_d T R := by
  classical
  intro Y hY hn
  by_cases h : ∃ t, M.mem t Y ∧ t ≠ z
  · obtain_dep ⟨t, htY, htz⟩ := h
    obtain_dep ⟨s, Q, G, i, U, V, hc, hs, ht⟩ := ((hG.nodes t).mp (hY t htY)).resolve_left htz
    obtainₛ D, hD := ⟪a ∈ U | ∃ b ∈ Y, Cons_d(z, i, a, b)⟫ using I
    obtain_dep ⟨a, ha, hmin⟩ := (gh_wide_bsub_valid_l I hH hc).2.wf D (fun a ha => ((hD a).mp ha).1)
      ⟨s, (hD s).mpr ⟨hs, t, htY, ht⟩⟩
    obtain_dep ⟨haU, b, hbY, hb⟩ := (hD a).mp ha
    refine ⟨b, hbY, fun v hv hr => ?_⟩
    obtain_dep ⟨r, hrU, hrv, hra⟩ := (gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc haU hb v).mp hr
    exact hmin r ((hD r).mpr ⟨hrU, v, hv, hrv⟩) hra
  · obtain_dep ⟨a, ha⟩ := hn
    refine ⟨a, ha, fun b hb hr => ?_⟩
    have eb : b = z := Classical.byContradiction (fun e => h ⟨b, hb, e⟩)
    exact tree_step_not_empty_l I hz (eb ▸ ((hG.edges.2 a b).mp hr).2.2)

theoremₛ gh_wide_bgraft_valid_l (hZF) ..
    (hω hA hz) (hzω : M.mem z ω)
    (hH hG)
    (hE : M.mem z E → ∃ i c, M.PairMember I i c H ∧ ∀ j d, M.PairMember I j d H → j = i) :
    Btree_d I ω A S T R N F := by
  have tree := gh_wide_bgraft_tree_l I hZF hω hA hz hzω hH hG
  have root := (hG.nodes z).mpr (Or.inl rfl)
  have funF : M.IsSetFunction I F := by
    refine ⟨hG.relation, fun t v w hv hw => ?_⟩
    obtain_dep ⟨s, Q, G, hs, hv⟩ := (hG.labels t v).mp hv
    have hw := (gh_wide_bgraft_labels_l I hZF hω hA hz hH hG hs w).mp hw
    obtain_dep ⟨i, U, V, hc, _, _⟩ := hs
    exact (gh_wide_bsub_valid_l I hH hc).2.leaf_fn.2 s v w hv hw
  refine_pack ⟨tree, hG.edges, gh_wide_bgraft_wf_l I hZF hω hA hz hH hG , ⟨z, hz, root⟩, ?_, funF, ?_, ?_⟩
  · intro t ht
    exact (hG.nodes t).mpr (((hG.negs t).mp ht).elim (fun h => Or.inl h.1)
      (fun ⟨s, Q, G, h, _⟩ => Or.inr ⟨s, Q, G, h⟩))
  · intro t v hv
    obtain_dep ⟨s, Q, G, hs, hv⟩ := (hG.labels t v).mp hv
    have htT := (hG.nodes t).mpr (Or.inr ⟨s, Q, G, hs⟩)
    have hneg := gh_wide_bgraft_negs_l I hZF hω hA hz hH hG hs
    obtain_dep ⟨i, U, V, hc, hs, ht⟩ := hs
    obtain_dep ⟨_, hvS, hn, he⟩ := (gh_wide_bsub_valid_l I hH hc).2.leaf s v hv
    refine ⟨htT, hvS, fun h => hn (hneg.mp h), fun b _ hb => ?_⟩
    balance [he] via [(gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc hs ht b).mp hb]
  · intro t htN
    rcases (hG.negs t).mp htN with ⟨e, he⟩ | ⟨s, Q, G, hs, hsQ⟩
    · subst t
      obtain_dep ⟨i, c, hic, hi⟩ := hE he
      obtain_dep ⟨hiω, U, V, Q, G, hp, _⟩ := hH.2 i c hic
      have hc : Bsub_d I H i U V Q G := ⟨c, hic, hp⟩
      obtain_dep ⟨_, b, _, _, _, hb⟩ := cons_exists_l I hZF hω hz hiω hzω (ds_empty_fun_l I hz)
      have hbR := (gh_wide_bgraft_root_child_l I hZF hω hA hz hzω hH hG b).mpr ⟨i, U, V, Q, G, hc, hb⟩
      refine ⟨b, ((hG.edges.2 z b).mp hbR).2.1, hbR, fun v _ hv => ?_⟩
      obtain_dep ⟨j, U', V', Q', G', ⟨d, hj, _⟩, hv⟩ :=
        (gh_wide_bgraft_root_child_l I hZF hω hA hz hzω hH hG v).mp hv
      exact cons_unique_l I hZF.1 (hi j d hj ▸ hv) hb
    · obtain_dep ⟨i, U, V, hc, hsU, ht⟩ := hs
      obtain_dep ⟨hi, hU⟩ := gh_wide_bsub_valid_l I hH hc
      obtain_dep ⟨r, hr, hrs, huniq⟩ := hU.neg s hsQ
      obtain_dep ⟨n, hn, hrf⟩ := (hA r).mp (hU.tree.1 r hr)
      obtain_dep ⟨_, b, _, _, _, hb⟩ := cons_exists_l I hZF hω hz hi hn hrf
      have hbR := (gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc hsU ht b).mpr ⟨r, hr, hb, hrs⟩
      refine ⟨b, ((hG.edges.2 t b).mp hbR).2.1, hbR, fun v _ hv => ?_⟩
      obtain_dep ⟨r', hr', hv, hr's⟩ := (gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc hsU ht v).mp hv
      exact cons_unique_l I hZF.1 (huniq r' hr' hr's ▸ hv) hb

theoremₛ gh_wide_bgraft_eval_l (hZF : M.Models ZF) {ω κ A S z H E T R N F i U V Q G x D W}
    (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z)
    (hH : GhWideBfam I ω κ A S H) (hG : Bgraft_d I ω z H E T R N F)
    (hc : Bsub_d I H i U V Q G) (hD : Bsem_d I T R N F x D) (hW : Bsem_d I U V Q G x W) :
    ∀ s, M.mem s U → ∀ t, Cons_d I z i s t → (M.mem t D ↔ M.mem s W) := by
  obtain_dep ⟨hi, hU⟩ := gh_wide_bsub_valid_l I hH hc
  let ρ : Env M 4 := (((⟨fun _ => z, fun _ => z⟩ : Env M 1).push i).push D).push W
  let φ : UnarySchema 4 := {
    code := closedₛ .forallE (.imp (cons_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 1) .newest)
      (.iff (.mem .newest (.bound 3)) (.mem (.bound 1) (.bound 2)))) }
  have hp s : φ.denote ρ s ↔ ∀ t, Cons_d I z i s t → (M.mem t D ↔ M.mem s W) := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      cons_sat_l I hZF.1, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]; rfl
  have hall := wf_rel_ind_l hZF hU.wf φ ρ (fun s hs ih => (hp s).mpr (by
    intro t ht
    have shift : Bshift_d I z H t s Q G := ⟨i, U, V, hc, hs, ht⟩
    have htT := (hG.nodes t).mpr (Or.inr ⟨s, Q, G, shift⟩)
    have neg := gh_wide_bgraft_negs_l I hZF hω hA hz hH hG shift
    have lab := gh_wide_bgraft_labels_l I hZF hω hA hz hH hG shift
    have lit : Blit_d I F x t ↔ Blit_d I G x s := exists_congr fun v => and_congr_left fun _ => lab v
    have uni : Buni_d I N F t ↔ Buni_d I Q G s :=
      and_congr (not_congr neg) (not_congr (exists_congr lab))
    have child : (∃ b, M.mem b T ∧ Rd_entry_d b t R ∧ M.mem b D) ↔
        ∃ r, M.mem r U ∧ Rd_entry_d r s V ∧ M.mem r W := by
      constructor
      · rintro ⟨b, _, hb, hbD⟩
        obtain_dep ⟨r, hr, hrb, hrs⟩ := (gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc hs ht b).mp hb
        exact ⟨r, hr, hrs, ((hp r).mp (ih r hr hrs) b hrb).mp hbD⟩
      · rintro ⟨r, hr, hrs, hrW⟩
        obtain_dep ⟨n, hn, hrf⟩ := (hA r).mp (hU.tree.1 r hr)
        obtain_dep ⟨_, b, _, _, _, hb⟩ := cons_exists_l I hZF hω hz hi hn hrf
        have hbR := (gh_wide_bgraft_child_l I hZF hω hA hz hH hG hc hs ht b).mpr ⟨r, hr, hb, hrs⟩
        exact ⟨b, ((hG.edges.2 t b).mp hbR).2.1, hbR, ((hp r).mp (ih r hr hrs) b hb).mpr hrW⟩
    exact (bsem_node_l I hD htT).trans ((or_congr lit
      (or_congr (and_congr neg (not_congr child)) (and_congr uni child))).trans (bsem_node_l I hW hs).symm)))
  exact fun s hs => (hp s).mp (hall s hs)

theoremₛ gh_wide_bgraft_value_l (hZF) ..
    (hω hA hz) (hzω : M.mem z ω)
    (hH hG hD) :
    M.mem z D ↔
      (M.mem z E ∧ ¬ ∃ i c, M.PairMember I i c H ∧ Bsat_d I ω A S c x) ∨
      (¬ M.mem z E ∧ ∃ i c, M.PairMember I i c H ∧ Bsat_d I ω A S c x) := by
  have child : (∃ b, M.mem b T ∧ Rd_entry_d b z R ∧ M.mem b D) ↔
      ∃ i c, M.PairMember I i c H ∧ Bsat_d I ω A S c x := by
    constructor
    · rintro ⟨b, _, hbR, hbD⟩
      obtain_dep ⟨i, U, V, Q, G, hc, hb⟩ := (gh_wide_bgraft_root_child_l I hZF hω hA hz hzω hH hG b).mp hbR
      obtain_dep ⟨_, hU⟩ := gh_wide_bsub_valid_l I hH hc
      obtain_dep ⟨W, hW, _⟩ := bsem_exists_unique_l I hZF hU.wf Q G x
      have hzW := (gh_wide_bgraft_eval_l I hZF hω hA hz hH hG hc hD hW z (gh_wide_bsub_root_l I hZF.1 hz hH hc) b hb).mp hbD
      obtain_dep ⟨c, hic, hp⟩ := hc
      exact ⟨i, c, hic, (bsat_root_l I hZF hp hU hW hz).mpr hzW⟩
    · rintro ⟨i, c, hic, hx⟩
      obtain_dep ⟨hi, U, V, Q, G, hp, hU⟩ := hH.2 i c hic
      have hc : Bsub_d I H i U V Q G := ⟨c, hic, hp⟩
      obtain_dep ⟨W, hW, _⟩ := bsem_exists_unique_l I hZF hU.wf Q G x
      obtain_dep ⟨_, b, _, _, _, hb⟩ := cons_exists_l I hZF hω hz hi hzω (ds_empty_fun_l I hz)
      have hbR := (gh_wide_bgraft_root_child_l I hZF hω hA hz hzω hH hG b).mpr ⟨i, U, V, Q, G, hc, hb⟩
      have hzW := (bsat_root_l I hZF hp hU hW hz).mp hx
      exact ⟨b, ((hG.edges.2 z b).mp hbR).2.1, hbR,
        (gh_wide_bgraft_eval_l I hZF hω hA hz hH hG hc hD hW z (gh_wide_bsub_root_l I hZF.1 hz hH hc) b hb).mpr hzW⟩
  obtain_dep ⟨neg, lab⟩ := gh_wide_bgraft_root_l I hZF hω hA hz hH hG
  have lit : ¬ Blit_d I F x z := fun ⟨s, hs, _⟩ => lab ⟨s, hs⟩
  have uni : Buni_d I N F z ↔ ¬ M.mem z E := ⟨fun h => fun he => h.1 (neg.mpr he),
    fun h => ⟨fun hn => h (neg.mp hn), lab⟩⟩
  have h := (bsem_node_l I hD ((hG.nodes z).mpr (Or.inl rfl))).trans
    (or_congr Iff.rfl (or_congr (and_congr neg (not_congr child)) (and_congr uni child)))
  simpa only [lit, false_or] using h

theoremₛ gh_wide_bjoin_exists_l (hZF : M.Models ZF) {ω κ A S z H E}
    (hω : M.IsOmega ω) (hA : Fseq_space_d I ω κ A) (hz : ∀ p, ¬ M.mem p z) (hzω : M.mem z ω)
    (hH : GhWideBfam I ω κ A S H)
    (hE : M.mem z E → ∃ i c, M.PairMember I i c H ∧ ∀ j d, M.PairMember I j d H → j = i) :
    ∃ c, Bjoin_d I ω z H E c ∧ Bcode_d I ω A S c ∧ ∀ x,
      Bsat_d I ω A S c x ↔
        (M.mem z E ∧ ¬ ∃ i d, M.PairMember I i d H ∧ Bsat_d I ω A S d x) ∨
        (¬ M.mem z E ∧ ∃ i d, M.PairMember I i d H ∧ Bsat_d I ω A S d x) := by
  obtain_dep ⟨T, R, N, F, hG⟩ := gh_wide_bgraft_exists_l I hZF hω hA hz hzω hH E
  have hc := gh_wide_bgraft_valid_l I hZF hω hA hz hzω hH hG hE
  obtain_dep ⟨c, hp⟩ := bpack_exists_l I T R N F
  refine ⟨c, ⟨T, R, N, F, hG, hp⟩, ⟨T, R, N, F, hp, hc⟩, fun x => ?_⟩
  obtain_dep ⟨D, hD, _⟩ := bsem_exists_unique_l I hZF hc.wf N F x
  exact (bsat_root_l I hZF hp hc hD hz).trans (gh_wide_bgraft_value_l I hZF hω hA hz hzω hH hG hD)

theoremₛ gh_wide_bcode_union_l (hZF) .. (hω hA hH) :
    ∃ c, Bcode_d I ω A S c ∧ ∀ x,
      Bsat_d I ω A S c x ↔ ∃ i d, M.PairMember I i d H ∧ Bsat_d I ω A S d x := by
  obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
  obtain_dep ⟨c, _, hc, hv⟩ := gh_wide_bjoin_exists_l I hZF hω hA hz hzω hH (E := z) (fun h => (hz z h).elim)
  exact ⟨c, hc, fun x => by simpa only [hz z, false_and, not_false_eq_true, true_and, false_or] using hv x⟩

#print axioms gh_wide_bjoin_exists_l
#print axioms gh_wide_bcode_union_l
end YesMetaZFC.SetTheory.Descriptive
