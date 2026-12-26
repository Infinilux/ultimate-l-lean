import UBBooleanWadgePull
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A single small wellfounded Boolean diagram or the comparison
prewellorder of a single small diagram, pulled back continuously.
All addresses bounded by μ; the label carrier is actual finite
natural words. -/
structure SmallDiagram (μ Q A E N L : M.Domain) : Prop where
  small : M.MemberSubset A μ
  wf : Wf_rel_d A E
  edges : ∀ p, M.mem p E → ∃ u v, M.mem u A ∧ M.mem v A ∧ KPair_d M p u v
  neg : M.MemberSubset N A
  labels : ∀ p, M.mem p L → ∃ u t, M.mem u A ∧ M.mem t Q ∧ KPair_d M p u t

include Z in
/-- Rebuild the structural product bounds from the actual relabelled
fields, not just their entry predicates. -/
theorem copy_small_diagram {μ U E N L Q S f A E' N' L' : M.Domain}
    (copy : SmallBooleanCopy Z μ U E N L Q S f A E' N' L')
    (wf : Wf_rel_d A E')
    (edrel : M.IsSetRelation I E') (labrel : M.IsSetRelation I L') :
    SmallDiagram μ Q A E' N' L' := by
  refine ⟨fun a aa=>((copy.carrier a).mp aa).1,wf,?_,fun n nn=>((copy.neg n).mp nn).1,?_⟩
  · intro p pe
    obtain ⟨u,v,uv⟩ := edrel p pe
    obtain ⟨ua,va,_⟩ := (copy.edge u v).mp ⟨p,uv,pe⟩
    exact ⟨u,v,ua,va,uv⟩
  · intro p pl
    obtain ⟨u,t,ut⟩ := labrel p pl
    obtain ⟨ua,tq,_⟩ := (copy.label u t).mp ⟨p,ut,pl⟩
    exact ⟨u,t,ua,tq,ut⟩

include Z in
theorem compressed_diagram {w R B D Q μ σ κ U E N L p : M.Domain}
    (real : Baire_d I w R) (words : Fseq_space_d I w w Q)
    (ad : AD_d I) (br : M.MemberSubset B R) (comp : Cm_d R B D)
    (bound : ∀ α, GhClosedRankBelow Z R Q D α → M.MemberSubset α σ)
    (oμ : M.IsOrdinal μ) (wμ : M.MemberSubset w μ)
    (oσ : M.IsOrdinal σ) (σμ : M.mem σ μ)
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (pu : M.mem p U)
    (wf : Wf_rel_d U E)
    (finiteLabels : ∀ p t, Rd_entry_d p t L → M.mem t Q)
    (read : ∀ x, M.mem x R → ∀ V, Bsem_d I U E N L x V → (M.mem p V ↔ M.mem x B)) :
    (∃ A E' N' L' q, SmallDiagram μ Q A E' N' L' ∧ M.mem q A ∧
      ∀ x, M.mem x R → ∀ V, Bsem_d I A E' N' L' x V → (M.mem q V ↔ M.mem x B)) ∨
    (∃ A E' N' L' h' δ z g P, SmallDiagram μ Q A E' N' L' ∧
      M.IsOrdinal δ ∧ M.MemberSubset δ μ ∧ M.mem z δ ∧ M.IsSetFunctionFromTo I h' δ A ∧
      M.IsSetFunctionFromTo I g R δ ∧ M.IsSetSurjectiveOnto I g R δ ∧
      (∀ x i, Rd_entry_d x i g ↔ M.mem x R ∧ SmallRank Z A E' N' L' h' δ z x i) ∧
      GhPackedOrdinalRank Z w R g P ∧ Reduces (M:=M) w R B P) := by
  obtain ⟨G,well,prune,transfer,uniq⟩ := gh_infinitary_boolean_prune Z oκ uκ wf
  have handle S (su : M.MemberSubset S U) (small : M.CardinalLessOrEqual I S μ)
      (closed : ∀ p, M.mem p S → ∀ q, M.mem q U → Rd_entry_d q p G → M.mem q S) :
      ∃ f A H C J, SmallBooleanCopy Z μ U G N L Q S f A H C J ∧ SmallDiagram μ Q A H C J := by
    obtain ⟨f,fi⟩ := small
    obtain ⟨A,H,C,J,copy⟩ := small_boolean_copy_exists Z su closed fi finiteLabels
    have wfH := small_boolean_copy_wf Z copy well
    exact ⟨f,A,H,C,J,copy,copy_small_diagram Z copy wfH copy.edgeRel copy.labelRel⟩
  rcases small_or_wide_forest Z real.1 oμ wμ oκ uκ pu oσ σμ well with
    ⟨S,su,ps,small,closed⟩|⟨a,δ,h,S,au,oδ,suc,hi,hr,su,small,hmap,closed⟩
  · obtain ⟨f,A,H,C,J,copy,diag⟩ := handle S su small closed
    obtain ⟨q,qμ,pq⟩ := copy.code.1.2.2 p ps
    have qa := (copy.carrier q).mpr ⟨qμ,p,ps,pq⟩
    refine .inl ⟨A,H,C,J,q,diag,qa,fun x xr V sem=>?_⟩
    obtain ⟨W,sw,_⟩ := bsem_exists_unique_l I Z wf N L x
    obtain ⟨V',sv,rv⟩ := small_boolean_copy_truth Z copy ((transfer x xr W).mp sw)
    obtain ⟨U',ss,unique⟩ := bsem_exists_unique_l I Z diag.wf C J x
    obtain rfl : V'=V := (unique V' sv).trans (unique V sem).symm
    exact (rv p q pq).trans (read x xr W sw)
  · obtain ⟨f,A,H,C,J,copy,diag⟩ := handle S su small closed
    have δμ : M.MemberSubset δ μ := fun i id=>((suc i).mp id).elim
      (fun is=>oμ.transitive σ σμ i is) (fun eq=>(Z.1.eq_of_same_members i σ eq).symm ▸ σμ)
    have hS : M.IsSetFunctionFromTo I h δ S := by
      refine ⟨hi.1.1,hi.1.2.1,fun i id=>?_⟩
      obtain ⟨q,_,iq⟩ := hi.1.2.2 i id
      exact ⟨q,hmap i q iq,iq⟩
    obtain ⟨h',h'fn,co⟩ := ZF.exists_compositionFunction Z I hS copy.code.1
    have compose i t : Rd_entry_d i t h' ↔ ∃ q, Rd_entry_d i q h ∧ Rd_entry_d q t f :=
      (co i t).trans ⟨And.right,fun h=>⟨h.elim fun q h=>hS.input_mem_of_pairMember h.1,h⟩⟩
    have hA : M.IsSetFunctionFromTo I h' δ A := by
      refine ⟨h'fn.1,h'fn.2.1,fun i id=>?_⟩
      obtain ⟨t,tμ,it⟩ := h'fn.2.2 i id
      obtain ⟨q,iq,qt⟩ := (compose i t).mp it
      exact ⟨t,(copy.carrier t).mpr ⟨tμ,q,hmap i q iq,qt⟩,it⟩
    obtain ⟨z,ze,zw⟩ := real.1.1.1
    have zδ : M.mem z δ := by
      rcases (Structure.IsOrdinal.of_no_members ze).trichotomy Z.1 oσ
        (KP.difference_exists_d K) (KP.intersection_exists_d K z σ) with eq|lt|gt
      · exact (suc z).mpr (.inr eq)
      · exact (suc z).mpr (.inl lt)
      · exact (ze σ gt).elim
    obtain ⟨g,gf,onto,rg⟩ := small_cell_rank_original Z oκ uκ wf prune au oδ hr hi.1 transfer copy diag.wf hmap compose zδ
    obtain ⟨P,pack⟩ := packed_exists Z real g
    have bad : ¬ Reduces (M:=M) w R P D := fun red=>
      KP.mem_irrefl_d K σ (bound δ (gh_packed_rank_reduction_closed Z real words oδ gf onto pack red) σ suc.predecessor_mem)
    have red := ((unary_wadge_semilinearity_of_ad Z real ad) D P B
      (fun x xd => ((comp x).mp xd).1) pack.1 (cm_symm_l br comp)).resolve_left bad
    exact .inr ⟨A,H,C,J,h',δ,z,g,P,diag,oδ,δμ,zδ,hA,gf,onto,rg,pack,red⟩

#print axioms compressed_diagram
end UltimateL.HODSeat.UBScaleSource
