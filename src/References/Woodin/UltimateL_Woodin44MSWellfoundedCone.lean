import UltimateL_Woodin44MSCountableChart

/-! Exact low-ordinal values at a wellfounded cone in the countable
real-coded active candidate graph. Every inequality below the ground
countable-ordinal cut is the genuine ultrapower-chart inequality. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate MSCandidateStep / msCandidateStep_m (w P Q T Pool e x i j) in M :=
  ⟪∃ t t' n m U V, Rq_ready_d(w,P,Q,T,Pool,e,w,x,t,n,U,i) ∧
    Rq_ready_d(w,P,Q,T,Pool,e,w,x,t',m,V,j) ∧ KP.succ0_sat_l(m,n) ∧ t ⊆ t'⟫

/-- When the original candidate is ready, the step predicate used in
MSSolution reduces to < on every genuinely countable parent label.
No arbitrary injection or embedding for the measure rows is supplied. -/
theorem ms_ready_step_iff {w P Q T Pool e θ C J x i j t t' n m U V a b : M.Domain}
    (hw : M.IsOmega w) (oθ : M.IsOrdinal θ) (pool : Rq_measure_pool_d w P Pool)
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (u : Rq_ready_d w P Q T Pool e w x t n U i)
    (v : Rq_ready_d w P Q T Pool e w x t' m V j)
    (suc : M.SuccessorOf m n) (sub : M.MemberSubset t t')
    (aθ : M.mem a θ) (small : M.CardinalLessOrEqual I a w) :
    Rq_label_step_d θ J U V a b ↔ M.mem b a := by
  obtain ⟨_,_,k,_,_,_,nU,_⟩ := u
  obtain ⟨_,_,l,_,_,ft,mV,cand⟩ := v
  have nU' : Rd_entry_d n U t' := nU.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
  obtain ⟨h,inj⟩ := small
  exact ms_actual_small_label_step_iff Z hw oθ pool charts cand ft nU' mV
    (fun k h => (suc k).mpr (.inl h)) aθ inj

theorem ms_countable_below_card {w θ a : M.Domain}
    (card : M.IsCardinal I θ) (wθ : M.mem w θ)
    (oa : M.IsOrdinal a) (small : M.CardinalLessOrEqual I a w) : M.mem a θ := by
  rcases KP.ordinal_trichotomy_l K oa card.1 with eq|lt|gt
  · exact (ZF.cardinal_not_le_member_l I Z card wθ (eq ▸ small)).elim
  · exact lt
  · obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I (oa.transitive.memberSubset gt)
    obtain ⟨h,hi⟩ := small
    exact (ZF.cardinal_not_le_member_l I Z card wθ (ZF.exists_compositionInjection Z I ji hi)).elim

theorem ms_countable_subset {w a b : M.Domain} (sub : M.MemberSubset a b)
    (small : M.CardinalLessOrEqual I b w) : M.CardinalLessOrEqual I a w := by
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨h,hi⟩ := small
  exact ZF.exists_compositionInjection Z I ji hi

/-- Every literal solution dominates the true native rank on a
wellfounded cone. The proof chooses the least failing TREE RANK in
the actual model; it does not induct on possibly nonstandard external
branches or assume the solution itself has countable range. -/
theorem ms_cone_true_rank_lower {w P Q T Pool e θ C J Λ x A D G f : M.Domain}
    (hw : M.IsOmega w) (ct : M.IsCardinal I θ) (wθ : M.mem w θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d w P Pool) (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (aw : M.MemberSubset A w) (edges : ∀ i j, M.mem i A → M.mem j A →
      (Rd_entry_d j i D ↔ MSCandidateStep w P Q T Pool e x i j))
    (wr : Wr_d I A D G) {γ : M.Domain} (gf : M.IsSetFunctionFromTo I G A γ)
    (small : M.CardinalLessOrEqual I γ w) (oγ : M.IsOrdinal γ)
    (sol : MSSolution w P Q T Pool e θ J Λ x f) :
    ∀ i r a, Rd_entry_d i r G → Rd_entry_d i a f → r=a ∨ M.mem r a := by
  obtainₛ Bad,br := ⟪r ∈ γ | ∃ i ∈ A, ∃ a ∈ r, rd_entry0_sat_l(i,r,G) ∧ rd_entry0_sat_l(i,a,f)⟫
  have no r (h : M.mem r Bad) : False := by
    obtain ⟨r,hb,least⟩ := KP.mem_minimal_exists_d K ⟨r,h⟩
    obtain ⟨rγ,i,iA,a,ar,ir,ia⟩ := (br r).mp hb
    have rOrd := (wr.2.2 i r ir).1
    have aOrd := oΛ.mem (sol.1.bound_l ia).2
    have rSmall := ms_countable_subset Z (oγ.transitive.memberSubset rγ) small
    have aSmall : M.CardinalLessOrEqual I a w := ms_countable_subset Z (rOrd.transitive.memberSubset ar) rSmall
    have aθ := ms_countable_below_card Z ct wθ aOrd aSmall
    obtain ⟨j,t,jA,ji,jt,at'⟩ := ((wr.2.2 i r ir).2 a).mp ar
    obtain ⟨b,bΛ,jb⟩ := sol.1.2.1 j (aw j jA)
    obtain ⟨u,v,n,m,U,V,ready,ready',suc,sub⟩ := (edges i j iA jA).mp ji
    have ba := (ms_ready_step_iff Z hw ct.1 pool charts ready ready' suc sub aθ aSmall).mp
      (sol.2.2 u v n m U V i j ready ready' suc sub a b ia jb)
    have gr := ((wr.2.2 i r ir).2 t).mpr ⟨j,t,jA,ji,jt,.inl rfl⟩
    have bt := at'.elim (fun eq => eq ▸ ba) (fun at₀ => (wr.2.2 j t jt).1.transitive a at₀ b ba)
    exact least t ((br t).mpr ⟨gf.output_mem_of_pairMember jt,j,jA,b,bt,jt,jb⟩) gr
  intro i r a ir ia
  rcases KP.ordinal_trichotomy_l K (wr.2.2 i r ir).1 (oΛ.mem (sol.1.bound_l ia).2) with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exact (no r ((br r).mpr ⟨gf.output_mem_of_pairMember ir,i,gf.input_mem_of_pairMember ir,a,gt,ir,ia⟩)).elim

/-- Change one closed outgoing cone of a genuine global solution to
its true ordinary rank, leaving ALL other coordinates unchanged.
Incoming edges stay legal by lowering their child; outgoing edges in
the cone are exactly ordinal descent in the original quotient chart. -/
theorem ms_cone_exact_solution {w P Q T Pool e θ C J Λ x A D G γ f : M.Domain}
    (hw : M.IsOmega w) (ct : M.IsCardinal I θ) (wθ : M.mem w θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d w P Pool) (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (aw : M.MemberSubset A w) (closed : ∀ i j, M.mem i A → MSCandidateStep w P Q T Pool e x i j → M.mem j A)
    (edges : ∀ i j, M.mem i A → M.mem j A →
      (Rd_entry_d j i D ↔ MSCandidateStep w P Q T Pool e x i j))
    (wr : Wr_d I A D G) (gf : M.IsSetFunctionFromTo I G A γ)
    (small : M.CardinalLessOrEqual I γ w) (oγ : M.IsOrdinal γ)
    (sol : MSSolution w P Q T Pool e θ J Λ x f) :
    ∃ g, MSSolution w P Q T Pool e θ J Λ x g ∧
      (∀ i r, Rd_entry_d i r G → Rd_entry_d i r g) ∧
      (∀ i a, ¬M.mem i A → (Rd_entry_d i a g ↔ Rd_entry_d i a f)) := by
  have low := ms_cone_true_rank_lower Z hw ct wθ oΛ pool charts aw edges wr gf small oγ sol
  have ff := fn0_function_l K sol.1
  obtainₛ (point) g,gg,rd := ⟪i ∈ w ↦ a ∈ Λ | (i ∈ A ∧ rd_entry0_sat_l(i,a,G)) ∨
    (i ∉ A ∧ rd_entry0_sat_l(i,a,f))⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aΛ,ia⟩ := ff.2.2 i iw
    by_cases hi : M.mem i A
    · obtain ⟨r,_,ir⟩ := gf.2.2 i hi
      refine ⟨r,(low i r a ir ia).elim (fun eq => eq ▸ aΛ) (fun h => oΛ.transitive a aΛ r h),
        .inl ⟨hi,ir⟩,?_⟩
      rintro b (⟨_,ib⟩|⟨nh,_⟩)
      · exact gf.1.2 i r b ir ib
      · exact (nh hi).elim
    · refine ⟨a,aΛ,.inr ⟨hi,ia⟩,?_⟩
      rintro b (⟨ih,_⟩|⟨_,ib⟩)
      · exact (hi ih).elim
      · exact ff.1.2 i a b ia ib
  have inside {i a} (h : M.mem i A) : Rd_entry_d i a g ↔ Rd_entry_d i a G :=
    (rd i a).trans ⟨fun ⟨_,p⟩ => p.elim And.right (fun k => (k.1 h).elim),fun ia => ⟨aw i h,.inl ⟨h,ia⟩⟩⟩
  have outside {i a} (h : ¬ M.mem i A) : Rd_entry_d i a g ↔ Rd_entry_d i a f :=
    (rd i a).trans ⟨fun ⟨_,p⟩ => p.elim (fun k => (h k.1).elim) And.right,
      fun ia => ⟨ff.input_mem_of_pairMember ia,.inr ⟨h,ia⟩⟩⟩
  have le {i a b} (ia : Rd_entry_d i a g) (ib : Rd_entry_d i b f) : a=b ∨ M.mem a b := by
    by_cases h : M.mem i A
    · exact low i a b ((inside h).mp ia) ib
    · exact .inl (ff.1.2 i a b ((outside h).mp ia) ib)
  refine ⟨g,⟨fn0_of_function_l K gg,?_,?_⟩,fun i _ h => (inside (gf.input_mem_of_pairMember h)).mpr h,
    fun i a h => outside (i:=i) (a:=a) h⟩
  · intro t n U i ready a ia
    obtain ⟨b,_,ib⟩ := ff.2.2 i ready.1
    obtain ⟨c,X,G₀,δ,q,uc,code,bδ⟩ := sol.2.1 t n U i ready b ib
    obtain ⟨_,X',G',δ',q',_,code',_,_,quot⟩ := charts.row U c uc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code'.unique_l code
    exact ⟨c,_,_,_,_,uc,code',(le ia ib).elim (fun eq => eq ▸ bδ) (fun ab => quot.ordinal.transitive b bδ a ab)⟩
  · intro t t' n m U V i j ru rv nm sub a b ia jb
    have step : MSCandidateStep w P Q T Pool e x i j := ⟨t,t',n,m,U,V,ru,rv,nm,sub⟩
    by_cases hi : M.mem i A
    · have hj := closed i j hi step
      have ir := (inside hi).mp ia
      have jr := (inside hj).mp jb
      have aSmall := ms_countable_subset Z (oγ.transitive.memberSubset (gf.output_mem_of_pairMember ir)) small
      apply (ms_ready_step_iff Z hw ct.1 pool charts ru rv nm sub
        (ms_countable_below_card Z ct wθ (wr.2.2 i a ir).1 aSmall) aSmall).mpr
      exact ((wr.2.2 i a ir).2 b).mpr ⟨j,b,hj,(edges i j hi hj).mpr step,jr,.inl rfl⟩
    · obtain ⟨b₀,_,jb₀⟩ := ff.2.2 j rv.1
      exact ms_child_label_lower Z charts (sol.2.2 t t' n m U V i j ru rv nm sub a b₀ ((outside hi).mp ia) jb₀)
        (le jb jb₀)

/-- A countable, internally wellfounded, child-closed fragment of
the actual candidate graph needs no additional rank or comparison
axiom to read its coordinate MINIMUM. -/
theorem ms_minimum_is_wf_cone_rank {w P Q T Pool e θ C J Λ x A D i a : M.Domain}
    (hw : M.IsOmega w) (ct : M.IsCardinal I θ) (wθ : M.mem w θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d w P Pool) (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (aw : M.MemberSubset A w) (closed : ∀ k j, M.mem k A → MSCandidateStep w P Q T Pool e x k j → M.mem j A)
    (edges : ∀ k j, M.mem k A → M.mem j A →
      (Rd_entry_d j k D ↔ MSCandidateStep w P Q T Pool e x k j))
    (wf : Wf_rel_d A D) (ii : M.mem i A) (minimum : MSMinimumAt w P Q T Pool e θ J Λ x i a) :
    ∃ γ G, M.IsOrdinal γ ∧ M.CardinalLessOrEqual I γ w ∧
      M.IsSetFunctionFromTo I G A γ ∧ Wr_d I A D G ∧ Rd_entry_d i a G := by
  obtain ⟨γ,G,oγ,gf,surj,wr⟩ := wr_exists_l I Z wf
  obtain ⟨u,inj⟩ := ZF.exists_inclusionInjection Z I aw
  have small := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) ⟨u,inj⟩ gf surj
  obtain ⟨f,sol,ia⟩ := minimum.1
  obtain ⟨r,_,ir⟩ := gf.2.2 i ii
  obtain ⟨g,gsol,applyRank,_⟩ := ms_cone_exact_solution Z hw ct wθ oΛ pool charts aw closed edges wr gf small oγ sol
  rcases ms_cone_true_rank_lower Z hw ct wθ oΛ pool charts aw edges wr gf small oγ sol i r a ir ia with eq|lt
  · exact ⟨γ,G,oγ,small,gf,wr,eq ▸ ir⟩
  · exact (minimum.2 r lt ⟨g,gsol,applyRank i r ir⟩).elim

#print axioms ms_cone_exact_solution
#print axioms ms_minimum_is_wf_cone_rank
#print axioms ms_ready_step_iff
#print axioms ms_cone_true_rank_lower
end UltimateL.Woodin44.MSCandidate
