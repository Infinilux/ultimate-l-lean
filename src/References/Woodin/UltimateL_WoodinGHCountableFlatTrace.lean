import UltimateL_WoodinGHCountablySupportedTerms
import UltimateL_WoodinGHHullCountableRoot

/-! The countable-support completion keeps every genuine term name. One
homogeneous real set then reads *all* the original native queries at the
given ready stage, including their negative answers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Ideal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ A S β F N L D C z f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)

include real dc idx in
theorem gh_one_presented_trace_for_chart {H : M.Domain}
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (st : M.mem S C) (ready : GhReadyAt (M:=M) S C st)
    (chart : GhNativeAt Z w R θ f g C H) :
    ∃ E P, GhPresented Z w R θ E ∧ Wc_map_d R P C H ∧
      (∀ a b u v, Rd_entry_d a u H → Rd_entry_d b v H → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) x, M.mem x R →
      (Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔ GhNativeRootDecoder (M:=M) C x φ) := by
  obtain ⟨E,P,ep,wf,rd,edge,anchors⟩ := gh_nativeAt_parts Z chart
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,h⟩ := ep
    exact fun u hu => ((h u).mp hu).1
  refine ⟨E,P,ep,wf,edge,?_⟩
  intro φ cl x xr
  rw [gh_trace_native_decoder_iff Z real dc idx xr er φ cl]
  refine ⟨?_,fun root => ⟨P,C,H,A,S,wf,rd,edge,anchors,ar,seed,⟨st,ready⟩,root⟩⟩
  rintro ⟨P',T,G,_,_,wf',rd',_,_,_,_,_,root⟩
  have same : Wc_map_d R P T G := by
    refine ⟨wf'.transitive,wf'.function,wf'.onto,?_⟩
    intro a aR y yt ay u ut
    refine (wf'.equation a aR y yt ay u ut).trans (exists_congr fun q => ?_)
    exact and_congr Iff.rfl (and_congr ((rd' q a).trans (rd q a).symm) Iff.rfl)
  exact same.unique_l Z wf ▸ root

include real ad dc th idx in
set_option maxHeartbeats 2700000 in
theorem gh_countable_flat_trace_exact
    (level : Ja_d (M:=M) S β C) (count : M.CardinalLessOrEqual J β w)
    (nz : M.mem z β) (ez : ∀ a, ¬ M.mem a z)
    (ar : M.MemberSubset A R) (origin : Seed (M:=M) A R S)
    (st : M.mem S C) (ready : GhReadyAt (M:=M) S C st)
    (seed : GhNativeAt Z w R θ f g S F) (nf : M.IsSetFunctionFromTo J N R β)
    (no : M.IsSetSurjectiveOnto J N R β) (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) β N))
    (whole : GhRankLabels (M:=M) w R z f g S F N β L)
    (tab : GhFlatTable (M:=M) w R z f g C L z C D) :
    ∃ H E P, GhFlatSub (M:=M) D H ∧ GhPresented Z w R θ E ∧ Wc_map_d R P C H ∧
      (∀ a b u v, Rd_entry_d a u D → Rd_entry_d b v D → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) x, M.mem x R →
      (Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔ GhNativeRootDecoder (M:=M) C x φ) := by
  obtain ⟨_,_,L₀,D₀,_,_,_,lo,db,inc,valid,edge,_⟩ := gh_flat_terms_on_countable_support Z
    real ad dc th idx level level.1 (fun _ => id) count nz ez seed nf no @cmp whole tab
  have inv : GhFlatSub (M:=M) D D₀ := fun p x px => (db _ _).mpr
    (gh_flat_hit_with_labels (gh_rank_label_sub (fun _ => id) whole lo) ((tab _ _).mp px))
  obtain ⟨_,_,_,wc,_,_,lit⟩ := gh_nativeAt_parts Z seed
  let ff := fn0_function_l K wc.function
  let zk := ZF.models_kpi_l Z
  have inside p x (px : Rd_entry_d p x L) : M.mem x C := by
    obtain ⟨_,_,_,_,_,_,⟨_,a⟩|⟨_,i,ib,_,v⟩⟩ := (whole _ _).mp px
    · exact Relative.ja_seed_l S zk level.2 _ (ff.output_mem_of_pairMember a)
    · exact Relative.ja_mem_l S zk ib v level.2
  have zw := num_mem_l Z.1 real.1 (show Num_d 0 z from ez)
  have single := gh_rank_table_single Z real idx ez zw ⟨S,st⟩ inside (gh_rank_label_single Z real idx ff nf.1.2 whole) tab
  have onto := gh_rank_genuine_range Z real idx level ⟨z,nz⟩ wc.onto no whole tab
  have mark x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) : Rd_entry_d a x D := by
    have at' := (real.2 _).mpr (fn0_function_l K xa.1)
    have rt := gh_omega_route_literal (e:=z) Z real idx xr xa
    have ax := (whole a x).mpr ⟨at',z,zw,a,at',rt,.inl ⟨ez,lit x a xr xa⟩⟩
    exact gh_flat_table_closed tab _ at' _ (inside _ _ ax) ⟨z,zw,a,at',rt,.inl ⟨ez,ax⟩⟩
  have v : GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D) := by
    apply gh_pc_congr Z valid
    exact fun p _ => exists_congr fun x => ⟨inc p x,inv p x⟩
  have ee : GhBinaryTest Z w R θ (GhMixedEdge (M:=M) D D) := by
    intro p q np nq
    apply gh_pc_congr Z (edge np nq)
    exact fun u _ => exists_congr fun x => exists_congr fun y => and_congr ⟨inc _ _,inv _ _⟩ (and_congr ⟨inc _ _,inv _ _⟩ Iff.rfl)
  obtain ⟨H,ch,keep⟩ := gh_flat_total_carrier_keep Z real ad dc th idx (Relative.ja_transitive_l S zk wc.transitive level.2)
    (fun p x h => ⟨((tab _ _).mp h).1,((tab _ _).mp h).2.1⟩) single onto mark v @ee
  obtain ⟨E,P,ep,wf,ed,truth⟩ := gh_one_presented_trace_for_chart Z real dc idx ar origin st ready ch
  exact ⟨H,E,P,keep,ep,wf,fun a b u v au bv => ed _ _ _ _ (keep _ _ au) (keep _ _ bv),truth⟩


variable {q x Ω : M.Domain} (ψ : Formula 1 3) (cl : ψ.FreeClosed)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

/- The single presented set at each club stage answers all stage queries, and
the prescribed bounded-entry query is genuinely true there. The original
finite names in D, including every operation, appear in the very same map. -/
include real ad dc th idx in
set_option maxHeartbeats 3200000 in
theorem gh_bounded_entry_club_flat_trace
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (ap : GhPresented Z w R θ A)
    (xr : M.mem x R) (dl : ψ.IsDelta0) (oq : M.IsOrdinal q)
    (small : M.CardinalLessOrEqual J q w) (hart : M.IsHartogsNumber J Ω w)
    (graph : GhEntryGraph (M:=M) Pat q x) :
    ∃ U, Oc_club_d Ω U ∧ ∀ b, M.mem b U → M.mem w b → ∀ T, Ja_d (M:=M) S b T →
      ∃ z F N L D H E P, GhRankLabels (M:=M) w R z f g S F N b L ∧
        GhFlatTable (M:=M) w R z f g T L z T D ∧ GhFlatSub (M:=M) D H ∧
        GhPresented Z w R θ E ∧ Wc_map_d R P T H ∧
        Rt_truth_d E R (ghTraceReal (ghEntryDecoder Pat) (gh_entry_decoder_closed Pat)) (fun i => [x,f,g].get i) ∧
        ∀ (φ : Formula 1 2) (c : φ.FreeClosed) y, M.mem y R →
          (Rt_truth_d E R (ghTraceReal φ c) (fun i => [y,f,g].get i) ↔ GhNativeRootDecoder (M:=M) T y φ) := by
  obtain ⟨U,hc,roots⟩ := gh_hull_roots Z real ar seed dc xr ψ cl dl oq small hart graph
  obtain ⟨_,_,_,_,E,P,F,ep,wc,rd,ed,lit⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed ap
  have chart : GhNativeAt Z w R θ f g S F := by
    refine ⟨E,P,ep,wc,?_,ed,fun y yr t yt => lit _ _ yr yt⟩
    exact fun a b => (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  refine ⟨U,hc,?_⟩
  intro b bu wb T level
  obtain ⟨_,⟨st,ready⟩,_,root⟩ := roots b bu T level
  obtain ⟨z,ez,zw⟩ := real.1.1.1
  have nz := level.1.transitive _ wb _ zw
  have bk := hc.1.1 b bu
  obtain ⟨N,Y,nf,no,yp,test⟩ := gh_presented_norm_cardinal_bound Z real ad dc th hart.1
    (gh_omega_one_presented_norm Z real ad dc th hart)
    (ZF.exists_inclusionInjection Z J (hart.1.transitive.memberSubset bk)) ⟨z,nz⟩
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {v} (j : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K j)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) b N) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,yp,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf)) _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  let zk := ZF.models_kpi_l Z
  obtain ⟨L,lab⟩ := gh_rank_label_table Z w z f g N
    (fun i X (ib : M.mem i b) (ix : Relative.Ja_value_d S i X) => Relative.ja_mem_l S zk ib ix level.2)
    (fn0_function_l K wc.function) (Relative.ja_seed_l S zk level.2)
  obtain ⟨D,tab⟩ := gh_flat_table_exists Z w R z f g T L z T
  obtain ⟨H,Y',P',keep,yp',wf,_,truth⟩ := gh_countable_flat_trace_exact Z real ad dc th idx
    level ((hart.2 b level.1).mp bk) nz ez ar seed st ready chart nf no @cmp lab tab
  exact ⟨z,F,N,L,D,H,Y',P',lab,tab,keep,yp',wf,(truth _ _ x xr).mpr root,truth⟩

/- The original trace-presentation interface, restricted to problem reals
that actually have an internally countable bounded-entry definition. -/
set_option maxHeartbeats 3200000 in
theorem gh_trace_presentation_at_bounded_entries : GhTraced fun {L} Z R =>
    ∀ w r f g x, GhCodeProblem Z R w r f g x →
      ∀ (q : L.Domain) (ψ : Formula 1 3) (cl : ψ.FreeClosed), ψ.IsDelta0 → L.IsOrdinal q →
        L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) q w.val →
        GhEntryGraph (M:=L) (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1) q x.val →
      ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
        ∃ (φ : Formula 1 2) (c : φ.FreeClosed) (Y : L.Domain),
          GhPresented Z w.val R θ Y ∧ Rt_truth_d Y R (ghTraceReal φ c) (fun i => [x.val,f.val,g.val].get i) := by
  intro V C cnt pc tr ω R A S hr sub ub t D w r f g x problem q ψ cl dl oq small graph θ th
  let B := la_model_zf_l S D t.transitive
  let i := ghHodIncl B
  let W := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨upper,lower,idx,xr,_⟩ := problem
  have ui := idx.image_l W B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full W lower upper xr
  let ad := gh_trace_ad V C cnt pc tr hr sub ub t
  let dc := gh_relative_dc C hr sub t _ upper.1
  obtain ⟨o,ez⟩ := KP.exists_empty (ZF.modelsKP B)
  obtain ⟨s,seed⟩ := seed_exists B o (t.real D)
  have ar : (relativeModel D S).MemberSubset o (t.real D) := fun a h => (ez a h).elim
  obtain ⟨Ω,one⟩ := ZF.exists_hartogsNumber B (kp_pair_l (ZF.modelsKP B)) w.val
  obtain ⟨U,hc,club⟩ := gh_bounded_entry_club_flat_trace B upper ad dc th ui ψ cl ar seed
    (gh_presented_empty B upper ad dc th ez) xx dl oq small one graph
  obtain ⟨b,bu,wb⟩ := hc.2 w.val (gh_hull_omega_lt B upper.1 one)
  obtain ⟨T,jt⟩ := Relative.ja_value_exists_l s (ZF.models_kpi_l B) b
  obtain ⟨_,_,_,_,_,_,E,_,_,_,_,ep,_,pass,_⟩ := club b bu wb T ⟨one.1.mem (hc.1.1 b bu),jt⟩
  exact ⟨_,_,E,ep,pass⟩

#print axioms gh_bounded_entry_club_flat_trace
#print axioms gh_trace_presentation_at_bounded_entries

#print axioms gh_one_presented_trace_for_chart
#print axioms gh_countable_flat_trace_exact
end UltimateL.Intro.RankMarker
