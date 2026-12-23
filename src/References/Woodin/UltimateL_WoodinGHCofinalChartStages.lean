import UltimateL_WoodinGHGenuineJensenOmega
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
/-! A *single internal*, compatible chain of native presentations along an
arbitrary internally strict cofinal countable schedule of relative Jensen levels.
The local premise is extension *from the specified input naming*, not just the
existence of an unrelated chart at each smaller ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S a δ V L F Q : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
set_predicate GhJensenReach / ghJensenReach_m (w R θ f g S a b) in M using Z,J,Z.1 :=
  ⟪∀ F, GhIndexedJensenChart(w,R,θ,f,g,S,a,F) → ∃ H, GhIndexedJensenChart(w,R,θ,f,g,S,b,H) ∧ GhStageLift(w,R,θ,f,g,F,H)⟫
set_predicate GhScheduleChart / ghScheduleChart_m (w R θ f g S Q i F) in M using Z,J,Z.1 :=
  ⟪∃ a, rd_entry0_sat_l(i,a,Q) ∧ GhIndexedJensenChart(w,R,θ,f,g,S,a,F)⟫
set_predicate GhScheduleAdvance / ghScheduleAdvance_m (w R θ f g S Q F G) in M using Z,J,Z.1 :=
  ⟪GhStageLift(w,R,θ,f,g,F,G) ∧ ∀ i ∈ w, GhScheduleChart(w,R,θ,f,g,S,Q,i,F) →
    ∀ j ∈ w, KP.succ0_sat_l(j,i) → GhScheduleChart(w,R,θ,f,g,S,Q,j,G)⟫

theorem gh_indexed_chart_rank_unique {a b : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ca : GhIndexedJensenChart Z w R θ f g S a F) (cb : GhIndexedJensenChart Z w R θ f g S b F) : a=b := by
  obtain ⟨T,ta,at'⟩ := ca; obtain ⟨U,ub,bu⟩ := cb
  have e : T=U := gh_nativeAt_unique_range Z at' bu
  subst U
  rcases KP.ordinal_trichotomy_l K oa ob with eq|lt|gt
  · exact eq
  · exact (KP.mem_irrefl_d K T (Relative.ja_mem_l S (ZF.models_kpi_l Z) lt ta ub)).elim
  · exact (KP.mem_irrefl_d K T (Relative.ja_mem_l S (ZF.models_kpi_l Z) gt ub ta)).elim

include real in
theorem gh_schedule_index_unique {i j : M.Domain} (co : M.IsCofinalOrdinalSequence J Q w δ)
    (iw : M.mem i w) (jw : M.mem j w) (ci : GhScheduleChart Z w R θ f g S Q i F)
    (cj : GhScheduleChart Z w R θ f g S Q j F) : i=j := by
  obtain ⟨a,ia,ca⟩ := ci; obtain ⟨b,jb,cb⟩ := cj
  have eq := gh_indexed_chart_rank_unique Z (co.1.1.mem (co.value_mem iw ia)) (co.1.1.mem (co.value_mem jw jb)) ca cb
  subst b
  have wo := real.1.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (wo.mem iw) (wo.mem jw) with eq|lt|gt
  · exact eq
  · exact (KP.mem_irrefl_d K a (co.isIncreasing.2 i iw j jw lt a a ia jb)).elim
  · exact (KP.mem_irrefl_d K a (co.isIncreasing.2 j jw i iw gt a a jb ia)).elim

include real dc in
set_option maxHeartbeats 1500000 in
theorem gh_choose_on_cofinal_schedule {C : M.Domain}
    (top : Relative.Ja_value_d S δ C) (co : M.IsCofinalOrdinalSequence J Q w δ)
    (qf : M.IsSetFunctionFromTo J Q w δ) (zeroQ : ∀ e, (∀ x, ¬ M.mem x e) → Rd_entry_d e a Q)
    (start : GhIndexedJensenChart Z w R θ f g S a F)
    (reach : ∀ b, M.mem b δ → ∀ c, M.mem c b → GhJensenReach Z w R θ f g S c b) :
    ∃ V L, M.IsSetFunctionFromTo J L w V ∧
      (∀ H, M.mem H V → M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ x, ¬ M.mem x e) → Rd_entry_d e F L) ∧
      (∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhScheduleChart Z w R θ f g S Q i H) ∧
      ∀ i j H G, M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j G L → GhStageLift Z w R θ f g H G := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨e,ee,ew⟩ := real.1.1.1
  obtain ⟨V₀,space⟩ := ZF.exists_functionSpace Z J R C
  obtainₛ V,vr := ⟪H ∈ V₀ | ∃ i ∈ w, GhScheduleChart(w,R,θ,f,g,S,Q,i,H)⟫
  obtainₛ D,drel,dr := ⟪H,G ∈ V | GhScheduleAdvance(w,R,θ,f,g,S,Q,H,G)⟫ using J
  have sv {i H} (iw : M.mem i w) (ch : GhScheduleChart Z w R θ f g S Q i H) : M.mem H V := by
    have ch' := ch
    obtain ⟨b,ib,X,lev,native⟩ := ch'
    obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z native
    have ff := fn0_function_l K wc.function
    have tc := Relative.ja_mono_l S zk (co.1.1.transitive b (co.value_mem iw ib)) lev top
    exact (vr H).mpr ⟨(space H).mpr ⟨ff.1,ff.2.1,fun p pr => by
      obtain ⟨z,zx,pz⟩ := ff.2.2 p pr; exact ⟨z,tc z zx,pz⟩⟩,i,iw,ch⟩
  have initial : GhScheduleChart Z w R θ f g S Q e F := ⟨a,zeroQ e ee,start⟩
  have serial H (hv : M.mem H V) : ∃ G, M.mem G V ∧ Rd_entry_d H G D := by
    obtain ⟨_,i,iw,chart⟩ := (vr H).mp hv
    obtain ⟨b,ib,ch⟩ := chart
    obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw
    obtain ⟨c,cd,jc⟩ := qf.2.2 j jw
    obtain ⟨G,cg,lift⟩ := reach c cd b (co.isIncreasing.2 i iw j jw sj.predecessor_mem b c ib jc) H ch
    have next : GhScheduleChart Z w R θ f g S Q j G := ⟨c,jc,cg⟩
    refine ⟨G,sv jw next,(dr H G).mpr ⟨hv,sv jw next,lift,?_⟩⟩
    intro i' iw' ci' j' _ sj'
    have eqi := gh_schedule_index_unique Z real co iw' iw ci' ⟨b,ib,ch⟩
    subst i'
    have eqj := Structure.SuccessorOf.eq Z.1 sj sj'
    exact Eq.mp (congrArg (fun n => GhScheduleChart Z w R θ f g S Q n G) eqj) next
  obtain ⟨L,lf,zero,step⟩ := dc V D F (sv ew initial) serial
  have next i j H G (sj : M.SuccessorOf j i) (ih : Rd_entry_d i H L) (jg : Rd_entry_d j G L) :=
    ((dr H G).mp (step i j H G sj ih jg)).2.2
  refine ⟨V,L,lf,fun H hv => (space H).mp ((vr H).mp hv).1,zero,?_,fun i j H G sj ih jg => (next i j H G sj ih jg).1⟩
  apply real.1.induction (fun i => ∀ H, Rd_entry_d i H L → GhScheduleChart Z w R θ f g S Q i H)
  · obtainₛ B,bb := ⟪i ∈ w | ∀ H, rd_entry0_sat_l(i,H,L) → GhScheduleChart(w,R,θ,f,g,S,Q,i,H)⟫ using J
    exact ⟨B,bb⟩
  · intro i ie H ih
    have ei : i=e := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (ie x) (ee x))
    subst i
    exact lf.1.2 e F H (zero e ee) ih ▸ initial
  · intro i iw ih j sj G jg
    obtain ⟨H,_,ih'⟩ := lf.2.2 i iw
    exact (next i j H G sj ih' jg).2 i iw (ih H ih') j (lf.input_mem_of_pairMember jg) sj
#print axioms gh_choose_on_cofinal_schedule
end UltimateL.Intro.RankMarker
