import UltimateL_WoodinGHCountableFlatTrace
import UltimateL_WoodinGHReadyODConcentration

/- A single bound for true entry certificates of all OD reals for a fixed
bounded matrix. No choice of witnesses or truth oracle for all stages. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R A S Ω U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (ψ : Formula 1 3) (cl : ψ.FreeClosed)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (φ : BinarySchema 1) in
set_predicate GhEntryLocated / ghEntryLocated_m (S x b) in M using φ :=
  ⟪∃ q ∈ b, GhEntryGraph(q,x) ∧ ∃ T, Relative.ja_value_sat_l(S,b,T) ∧
    ∀ p ∈ x, ∃ t ∈ T, binary_pred_anchor_l(constₛ(1,q),p,t,q)⟫

include real ad dc in
set_option maxHeartbeats 3000000 in
theorem gh_common_entry_support (dl : ψ.IsDelta0)
    (hart : M.IsHartogsNumber J Ω w) (seed : Seed (M:=M) A R S) :
    ∃ a, M.mem a Ω ∧ ∀ x, M.mem x R → Od_d x →
      (∃ q, M.mem q Ω ∧ GhEntryGraph (M:=M) Pat q x) →
      ∃ b, M.mem b a ∧ GhEntryLocated (M:=M) Pat S x b := by
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  let zk := ZF.models_kpi_l Z
  obtain ⟨U,lev⟩ := Relative.ja_value_exists_l S zk Ω
  have ju : Ja_d (M:=M) S Ω U := ⟨hart.1,lev⟩
  obtainₛ O,o := ⟪x ∈ R | Od_d(x) ∧ ∃ q ∈ Ω, GhEntryGraph[Pat] (q,x)⟫
  obtainₛ V,un := ⟪R ∪ Ω⟫
  obtainₛ Q,_rel,qrel := ⟪x,b ∈ V | GhEntryLocated[Pat] (S,x,b)⟫ using J
  have small := gh_od_reals_countable Z real ad dc (D:=O) (fun y h => ((o y).mp h).1)
    (fun y h => ((o y).mp h).2.1)
  have total x (xo : M.mem x O) : ∃ b, M.mem b Ω ∧ Rd_entry_d x b Q := by
    obtain ⟨xr,_,q,qk,graph⟩ := (o x).mp xo
    have oq := hart.1.mem qk
    have top := gh_hull_cover Z real wk reg seed ju dc xr ψ cl dl oq ((hart.2 q oq).mp qk)
      (fun p => (graph p).mp)
    obtain ⟨j,jk,all⟩ := gh_entry_cover_bound Z wk reg ju Pat
      (fn0_of_function_l K ((real.2 x).mp xr)) top
    obtain ⟨m,mk,jm,qm⟩ := gh_max_nat Z hart.1 jk qk
    obtain ⟨b,bk,mb⟩ := reg.isLimitOrdinal.2.2 m mk
    have qb : M.mem q b := by
      rcases KP.ordinal_trichotomy_l K oq (hart.1.mem mk) with eq|lt|gt
      · exact eq.symm ▸ mb
      · exact (hart.1.mem bk).transitive _ mb _ lt
      exact (KP.mem_irrefl_d K _ (qm m gt)).elim
    obtain ⟨T,jt⟩ := Relative.ja_value_exists_l S zk b
    exact ⟨b,bk,(qrel _ _).mpr ⟨(un _).mpr (.inl xr),(un _).mpr (.inr bk),q,qb,graph,T,jt,
      all b T bk (fun i ij => (hart.1.mem bk).transitive _ mb _ (jm i ij)) ⟨hart.1.mem bk,jt⟩⟩⟩
  obtain ⟨G,gf,sel⟩ := gh_play_choice Z hart.1 ⟨w,wk⟩ O total
  obtain ⟨a,ak,bnd⟩ := gh_small_assignment_bound Z reg wk small gf
  refine ⟨a,ak,fun x xr od ent => ?_⟩
  have xo := (o x).mpr ⟨xr,od,ent⟩
  obtain ⟨b,_,xb⟩ := gf.2.1 x xo
  exact ⟨b,bnd x b xb,((qrel _ _).mp (sel _ xo _ xb)).2.2⟩

include real ad dc in
set_option maxHeartbeats 2400000 in
theorem gh_common_entry_ready_club (dl : ψ.IsDelta0)
    (hart : M.IsHartogsNumber J Ω w) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) :
    ∃ C, Oc_club_d Ω C ∧ ∀ b, M.mem b C → ∀ T, Ja_d (M:=M) S b T →
      ∃ st : M.mem S T, GhReadyAt (M:=M) S T st ∧ ∀ x, M.mem x R → Od_d x →
        (∃ q, M.mem q Ω ∧ GhEntryGraph (M:=M) Pat q x) →
          ∃ q, M.mem q T ∧ M.IsOrdinal q ∧ GhEntryGraph (M:=M) Pat q x ∧
            GhEntryCover (M:=M) Pat q x T ∧ GhNativeRootDecoder (M:=M) T x (ghEntryDecoder Pat) := by
  let zk := ZF.models_kpi_l Z
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨a,ak,save⟩ := gh_common_entry_support Z real ad dc ψ cl dl hart seed
  obtain ⟨V,hv,rs⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨W,hw,tw⟩ := oc_tail_club_l K reg.isLimitOrdinal ak
  obtain ⟨C,hc,rd⟩ := oc_inter_club_l J Z real.1 wk reg hv hw
  refine ⟨C,hc,fun b bc T level => ?_⟩
  obtain ⟨bv,bw⟩ := (rd b).mp bc
  obtain ⟨_,ab⟩ := (tw b).mp bw
  obtain ⟨tr,_,st,ready⟩ := (rs b bv).2.2 T level.2
  refine ⟨st,ready,fun x xr od ent => ?_⟩
  obtain ⟨j,ja,q,qj,graph,Q,jQ,cover⟩ := save x xr od ent
  have jb := level.1.transitive _ ab _ ja
  have qb := level.1.transitive _ jb _ qj
  have qt := ja_ordinal_subset_l zk seed.transitive level.1 level.2 q qb
  have oq := level.1.mem qb
  have into := Relative.ja_mono_l S zk (level.1.transitive.memberSubset jb) jQ level.2
  have lift : GhEntryCover (M:=M) Pat q x T := fun p px => (cover p px).imp fun t h => ⟨into _ h.1,h.2⟩
  have xt : M.mem x T := by
    obtain ⟨t,pair,tc⟩ := seed
    exact tr R (tr S st R (tc.1 t tc.2.1 R ((pair R).mpr (.inr rfl)))) x xr
  exact ⟨q,qt,oq,graph,lift,gh_entry_native_root Z ψ cl dl tr xt qt oq lift
    (fun p _ t _ yes => (graph p).mpr ⟨t,yes⟩)⟩


variable {θ f g : M.Domain}
include real ad dc in
set_option maxHeartbeats 2400000 in
theorem gh_common_entry_single_trace (dl : ψ.IsDelta0)
    (hart : M.IsHartogsNumber J Ω w) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (th : Theta J R θ) (idx : Kc_index_d J w f g) (ap : GhPresented Z w R θ A) :
    ∃ b T E P H, M.mem b Ω ∧ Ja_d (M:=M) S b T ∧ GhPresented Z w R θ E ∧ Wc_map_d R P T H ∧
      (∀ (φ : Formula 1 2) (c : φ.FreeClosed) y, M.mem y R →
        (Rt_truth_d E R (ghTraceReal φ c) (fun i => [y,f,g].get i) ↔ GhNativeRootDecoder (M:=M) T y φ)) ∧
      ∀ x, M.mem x R → Od_d x → (∃ q, M.mem q Ω ∧ GhEntryGraph (M:=M) Pat q x) →
        ∃ q, M.mem q T ∧ M.IsOrdinal q ∧ GhEntryGraph (M:=M) Pat q x ∧ GhEntryCover (M:=M) Pat q x T ∧
          Rt_truth_d E R (ghTraceReal (ghEntryDecoder Pat) (gh_entry_decoder_closed Pat)) (fun i => [x,f,g].get i) := by
  obtain ⟨C,hc,club⟩ := gh_common_entry_ready_club Z real ad dc ψ cl dl hart ar seed
  obtain ⟨b,bc,_⟩ := hc.2 w (gh_hull_omega_lt Z real.1 hart)
  have bk := hc.1.1 b bc
  obtain ⟨T,jt⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l Z) b
  have level : Ja_d (M:=M) S b T := ⟨hart.1.mem bk,jt⟩
  obtain ⟨st,ready,roots⟩ := club b bc T level
  obtain ⟨Y,Q,H,py,wc,rd,ed,lit⟩ := gh_presented_all_countable_jensen_levels Z real ad dc th idx ar seed ap
    level ((hart.2 b level.1).mp bk)
  have chart : GhNativeAt Z w R θ f g T H := by
    refine ⟨Y,Q,py,wc,?_,ed,fun y yr t yt => lit _ _ yr yt⟩
    exact fun a b => (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨E,P,pres,wt,_,truth⟩ := gh_one_presented_trace_for_chart Z real dc idx ar seed st ready chart
  refine ⟨b,T,E,P,H,bk,level,pres,wt,truth,fun x xr od ent => ?_⟩
  obtain ⟨q,qt,oq,graph,cv,root⟩ := roots x xr od ent
  exact ⟨q,qt,oq,graph,cv,(truth _ _ x xr).mpr root⟩

set_option maxHeartbeats 2400000 in
theorem gh_traced_hod_common_entries (dl : ψ.IsDelta0) : GhTraced fun {L} Z R =>
    ∀ (w r f g : (hod_model_l Z).Domain),
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
      Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z)))) w r →
      Kc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z)))) w f g →
      ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∃ E Ω, GhPresented Z w.val R θ E ∧ L.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) Ω w.val ∧
        ∀ x : (hod_model_l Z).Domain, (hod_model_l Z).mem x r →
          (∃ q, L.mem q Ω ∧ GhEntryGraph (M:=L) Pat q x.val) →
          Rt_truth_d E R (ghTraceReal (ghEntryDecoder Pat) (gh_entry_decoder_closed Pat))
            (fun i => [x.val,f.val,g.val].get i) := by
  intro V C cnt pc tr ω R A S hr sub ub t D w r f g upper lower idx θ th
  let B := la_model_zf_l S D t.transitive
  let i := ghHodIncl B
  let W := ZFC.models_zf_l (hod_zfc B)
  have ui := idx.image_l W B i.map i.inj i.full lower.1
  let ad := gh_trace_ad V C cnt pc tr hr sub ub t
  let dc := gh_relative_dc C hr sub t _ upper.1
  obtain ⟨o,ez⟩ := KP.exists_empty (ZF.modelsKP B)
  obtain ⟨s,seed⟩ := seed_exists B o (t.real D)
  have ar : (relativeModel D S).MemberSubset o (t.real D) := fun a h => (ez a h).elim
  obtain ⟨Ω,one⟩ := ZF.exists_hartogsNumber B (kp_pair_l (ZF.modelsKP B)) w.val
  obtain ⟨_,_,E,_,_,_,_,ep,_,_,all⟩ := gh_common_entry_single_trace B upper ad dc ψ cl dl one ar seed th ui
    (gh_presented_empty B upper ad dc th ez)
  refine ⟨E,Ω,ep,one,fun x xr ent => ?_⟩
  obtain ⟨_,_,_,_,_,yes⟩ := all x.val (real_image B i.inj i.full W lower upper xr) (hod_od_l x.property) ent
  exact yes

#print axioms gh_common_entry_single_trace
#print axioms gh_traced_hod_common_entries

#print axioms gh_common_entry_support
#print axioms gh_common_entry_ready_club
end UltimateL.Intro.RankMarker
