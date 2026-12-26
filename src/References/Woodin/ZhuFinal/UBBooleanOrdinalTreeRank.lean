import UBBooleanActualLocal

/-! A ZF-only lift of the library's actual least-child construction
from natural-number labels to ordinal labels. This matters because the
common trace contains a pointclass as seed, not a single subset of R;
DC for a principal UB seed cannot simply be applied to the pointclass seed. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
theorem ordinal_tree_pruned_branch_l (hZF : M.Models ZF) {ω X A τ T} (hw : M.IsOmega ω) (oτ : M.IsOrdinal τ)
    (hA : Fseq_space_d I ω X A) (ha : M.CardinalLessOrEqual I A τ) (ht : Tree_d A T)
    (hne : ∃ s, M.mem s T) (hs : ∀ s, M.mem s T → ∃ t, M.mem t T ∧ Step_d I ω s t) :
    ∃ f, M.IsSetFunctionFromTo I f ω X ∧ Branch_d A T f := by
  obtain_dep ⟨E, he⟩ := ha
  obtain_dep ⟨R, hr⟩ := tree_edges_l I hZF ω T
  let ρ : Env M 3 := ((⟨fun _ => R, fun _ => R⟩ : Env M 1).push E).push T
  let φ : BinarySchema 3 := { code := closedₛ .conj (.mem .newest (.bound 2)) (.existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4))
    (nj_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest))) }
  have hp s t : φ.denote ρ s t ↔ M.mem t T ∧ ∃ j, M.PairMember I t j E ∧ Nj_d I R E T s j := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I, nj_sat_l I hZF.1]; rfl
  obtain_dep ⟨F, hf, ef⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := T) (target := T)
    (by
      intro s hsT
      obtain_dep ⟨t, htT, hst⟩ := hs s hsT
      obtain_dep ⟨j, hj⟩ := nj_exists_l I hZF he.1 ⟨t, ht.1 t htT, (hr.2 s t).mpr ⟨hsT, htT, hst⟩, htT⟩
      obtain_dep ⟨u, hu, _, huj⟩ := hj.1
      exact ⟨u, (hp s u).mpr ⟨hu, j, huj, hj⟩⟩)
    (by
      intro s _ t u ht' hu'
      obtain_dep ⟨_, j, htj, hj⟩ := (hp s t).mp ht'
      obtain_dep ⟨_, k, huk, hk⟩ := (hp s u).mp hu'
      exact he.2 t u j htj (nj_unique_l I hZF.1 oτ he.1 hk hj ▸ huk))
    (fun s t _ ht' => ((hp s t).mp ht').1)
  obtain_dep ⟨z, hz, hzω⟩ := hw.1.1
  have hzA := (hA z).mpr ⟨z, hzω, ds_empty_fun_l I hz⟩
  have hzT := hne.elim fun s hs => ht.2 s hs z hzA (fun p hp => (hz p hp).elim)
  obtain_dep ⟨f, hff, path⟩ := ds_path_l I hZF hw (fun s hs => (hA s).mp (ht.1 s hs)) hf hz hzT (by
    intro s t hst
    obtain_dep ⟨_, j, htj, hj⟩ := (hp s t).mp ((ef s t).mp hst).2
    obtain_dep ⟨u, _, hus, huj⟩ := hj.1
    exact he.2 u t j huj htj ▸ ((hr.2 s u).mp hus).2.2)
  refine ⟨f, hff, (tree_branch_l I hZF hw hA hff).mpr ?_⟩
  intro n hn
  obtain_dep ⟨s, hs, hsf, hsub⟩ := path n hn
  exact ⟨s, hs, (ds_restrict_iff_l I hsf hff.1).mpr hsub⟩

theorem ordinal_tree_wf_of_no_branch_l (hZF : M.Models ZF) {ω X A τ T R} (hw : M.IsOmega ω) (oτ : M.IsOrdinal τ)
    (hA : Fseq_space_d I ω X A) (ha : M.CardinalLessOrEqual I A τ) (ht : Tree_d A T)
    (hr : Edge_d I ω T R) (hn : ∀ f, M.IsSetFunctionFromTo I f ω X → ¬ Branch_d A T f) : Wf_rel_d T R := by
  classical
  intro Q hQT hQ
  apply Classical.byContradiction
  intro hmin
  have next q (hq : M.mem q Q) : ∃ v, M.mem v Q ∧ Step_d I ω q v := by
    apply Classical.byContradiction
    intro h
    exact hmin ⟨q, hq, fun v hv hvr => h ⟨v, hv, ((hr.2 q v).mp hvr).2.2⟩⟩
  obtain_dep ⟨P, hP⟩ := ktree_exists_l (ZF.modelsKP hZF) A Q
  have sub : M.MemberSubset P T := fun s hs => ((hP s).mp hs).2.elim fun q hq =>
    ht.2 q (hQT q hq.1) s ((hP s).mp hs).1 hq.2
  have tree : Tree_d A P := ⟨fun s hs => ((hP s).mp hs).1, fun s hs t ht hts => by
    obtain_dep ⟨_, q, hq, hsq⟩ := (hP s).mp hs
    exact (hP t).mpr ⟨ht, q, hq, fun p hp => hsq p (hts p hp)⟩⟩
  have pruned s (hs : M.mem s P) : ∃ t, M.mem t P ∧ Step_d I ω s t := by
    obtain_dep ⟨hsA, q, hqQ, hsq⟩ := (hP s).mp hs
    obtain_dep ⟨v, hvQ, hqv⟩ := next q hqQ
    obtain_dep ⟨n, hn, hsf⟩ := (hA s).mp hsA
    obtain_dep ⟨l, hl, hqf⟩ := (hA q).mp (ht.1 q (hQT q hqQ))
    obtain_dep ⟨m, hm, hvf⟩ := (hA v).mp (ht.1 v (hQT v hvQ))
    obtain_dep ⟨hml, hqv⟩ := (tree_step_iff_l I hZF hw hl hm hqf hvf).mp hqv
    have hnl : M.MemberSubset n l := fun i hi => by
      obtain_dep ⟨a, _, hia⟩ := hsf.2.2 i hi
      exact hqf.input_mem_of_pairMember (hia.elim fun p hp => ⟨p, hp.1, hsq p hp.2⟩)
    have hnm : M.mem n m := by
      rcases (hw.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare n hn l hl with e | e | e
      · exact (hZF.1.eq_of_same_members n l e).symm ▸ hml.predecessor_mem
      · exact (hml n).mpr (Or.inl e)
      · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) l (hnl l e)).elim
    obtain_dep ⟨u, hu, huω⟩ := hw.1.2 n hn
    have hum : M.MemberSubset u m := fun i hi => ((hu i).mp hi).elim
      (fun hi => (hml i).mpr (Or.inl (hnl i hi))) (fun e => (hZF.1.eq_of_same_members i n e).symm ▸ hnm)
    obtain_dep ⟨t, htv⟩ := ZF.exists_restriction hZF I v u
    have htf := htv.isSetFunctionFromTo hvf hum
    have hst := ds_prefix_mono_l I hsf htf.1 ((ds_restrict_iff_l I hsf hvf.1).mpr
      (fun p hp => hqv p (hsq p hp))) htv (fun i hi => (hu i).mpr (Or.inl hi))
    exact ⟨t, (hP t).mpr ⟨(hA t).mpr ⟨u, huω, htf⟩, v, hvQ, (ds_restrict_iff_l I htf hvf.1).mp htv⟩,
      (tree_step_iff_l I hZF hw hn huω hsf htf).mpr ⟨hu, hst⟩⟩
  have hne : ∃ s, M.mem s P := hQ.elim fun q hq => ⟨q, (hP q).mpr ⟨ht.1 q (hQT q hq), q, hq, fun _ => id⟩⟩
  obtain_dep ⟨f, hf, hbranch⟩ := ordinal_tree_pruned_branch_l I hZF hw oτ hA ha tree hne pruned
  exact hn f hf (fun s hs hsf => sub s (hbranch s hs hsf))


section
variable (hZF : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP hZF)
theorem ordinal_tree_rank_onto_l {ω X F T τ : M.Domain} (hw : M.IsOmega ω) (oτ : M.IsOrdinal τ) (ha : M.CardinalLessOrEqual J F τ)
    (space : Fseq_space_d J ω X F) (tree : Tree_d F T)
    (no : ∀ f, M.IsSetFunctionFromTo J f ω X → ¬ Branch_d F T f) :
    ∃ α H, Cg_rank_d ω X T α H ∧ M.IsSetSurjectiveOnto J H T α := by
  obtain_dep ⟨E, edges⟩ := tree_edges_l J hZF ω T
  obtain_dep ⟨α, H, ha, fn, onto, rank⟩ := wr_exists_l J hZF
    (ordinal_tree_wf_of_no_branch_l J hZF hw oτ space ha tree edges no)
  have decrease s t a b (hs : Rd_entry_d s a H) (ht : Rd_entry_d t b H)
      (step : Tb_step_d ω X s t) : M.mem b a := by
    have hsT := fn.input_mem_of_pairMember hs
    have htT := fn.input_mem_of_pairMember ht
    exact ((rank.2.2 s a hs).2 b).mpr ⟨t, b, htT, (edges.2 s t).mpr
      ⟨hsT, htT, (tb_step_l hZF hw space (tree.1 s hsT) (tree.1 t htT)).mp step⟩, ht, Or.inl rfl⟩
  exact ⟨α, H, ⟨ha, fn0_of_function_l (ZF.modelsKP hZF) fn, decrease,
    tb_rank_prefix_l hZF hw space tree ha (fn0_of_function_l (ZF.modelsKP hZF) fn) decrease⟩, onto⟩


#print axioms ordinal_tree_pruned_branch_l
#print axioms ordinal_tree_wf_of_no_branch_l
#print axioms ordinal_tree_rank_onto_l
end
end UltimateL.HODSeat.UBScaleSource
