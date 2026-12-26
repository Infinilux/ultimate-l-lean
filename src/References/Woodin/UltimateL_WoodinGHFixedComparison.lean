import UltimateL_WoodinGHWitnessReflection

/-! Verify the reduction against the earlier hypotheses. The basis supplies
a different witness and the map covers certify only its trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse

set_option maxHeartbeats 2600000 in
theorem gh_fixed_agreement_of_basis_and_covers (basis : GhFiniteBasis)
    (covers : GhCodeMapCovers) : ¬ GhFixedDisagreement := by
  rintro ⟨V,C,count,u,w,R,A,S,hr,sub,ub,t,d,k,_,uk,v,r,x,real,xr,out,split⟩
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := hod_model_l B
  let L := relativeModel D S
  let U := t.real D
  let j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let inc : FullMap (d.model HZ) K := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  obtain ⟨a,b,ab⟩ := kc_index_exists_l (ZFC.models_zf_l k) real.1
  obtain ⟨⟨E₀,la,es,_,truth⟩,miss⟩ := split a b ab
  let f := a.val
  let g := b.val
  have idx := ab.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full real.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  let i := ghHodIncl B
  obtain ⟨ω,upper⟩ := Wadge.reflect_reals D B j (r := U) hr
  obtain rfl : ω = v.val.val := upper.1.eq_l B.1
    (image_omega_kp_l i.map i.inj i.full HZ (ZF.modelsKP B) lower.1)
  have eq : w = e.map v.val.val := hr.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map v.val.val) (e.map U) := eq ▸ hr
  have up := idx.image_l HZ B i.map i.inj i.full lower.1
  have xx : L.mem x.val.val U := out
  let E₁ : L.Domain := ⟨E₀,la⟩
  let ψ := ghTraceReal decode decode_closed
  have er₁ : L.MemberSubset E₁ U := fun y hy => es y.val hy
  let values : Fin 3 → L.Domain := fun j => [x.val.val,f.val,g.val].get j
  have actual : Rt_truth_d E₁ U ψ values := by
    apply (rt_truth_of_full_real_set e ψ values).mpr
    have same : e.map ∘ values = fun j => [x.val.val.val,a.val.val.val,b.val.val.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    exact (congrArg (Rt_truth_d (M := V) E₀ R ψ) same).mpr truth
  let args : Fin 3 → K.Domain := fun i => [x.val,f,g].get i
  have vr : ∀ j, K.mem (args j) r.val :=
    Fin.cases xr (Fin.cases ((lower.2 f).mpr (fn0_function_l (ZF.modelsKP HZ) idx.fst))
      (Fin.cases ((lower.2 g).mpr (fn0_function_l (ZF.modelsKP HZ) idx.snd)) (fun j => j.elim0)))
  have vs : ∀ j, L.mem ([x.val.val,f.val,g.val].get j) U :=
    Fin.cases xx (Fin.cases ((upper.2 f.val).mpr (fn0_function_l (ZF.modelsKP B) up.fst))
      (Fin.cases ((upper.2 g.val).mpr (fn0_function_l (ZF.modelsKP B) up.snd)) (fun j => j.elim0)))
  have vo : ∀ j, Od_d (M := L) ([x.val.val,f.val,g.val].get j) :=
    Fin.cases (hod_od_l x.val.property) (Fin.cases (hod_od_l f.property)
      (Fin.cases (hod_od_l g.property) (fun j => j.elim0)))
  have base : GhFiniteBasisAt (M := L) U := basis V C count u.woodins hr sub ub t
  obtain ⟨E,er,pass,low,rows⟩ := gh_choose_finite_rows base vs ψ (ghRealQueries ψ) ⟨E₁,er₁,actual⟩
  have hits : GhFiniteHits B r.val U E (ghRealQueries ψ) := gh_hits_of_sigma_rows B lower upper base vs vo rows
  obtain ⟨P,test,mark⟩ := (gh_trace_real_truth B C e upper full up er xx decode decode_closed).mp pass
  have sol : GhLowSolution B U v.val f g x.val E P :=
    ⟨gh_code_of_graph_test B C e upper full up decode_closed test,low⟩
  obtain ⟨T,trace⟩ := gh_low_trace B upper lower sol
  have hit : Rt_truth_d T r.val ψ args := by
    apply (gh_finite_real_truth B lower upper trace ψ hits args vr).mpr
    have same : Subtype.val ∘ args = fun j => [x.val.val,f.val,g.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    rw [same]
    exact pass
  have problem : GhCodeProblem B U v.val r.val f g x.val :=
    ⟨upper,lower,idx,xr,E,P,sol.1⟩
  have cover := covers V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol mark
    d k uk v.property r.property
  have small := gh_count_submodel (V := V) (N := K) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  have cert := gh_local_code_of_map_cover B d k lower small trace cover
  have tr : K.MemberSubset T r.val := fun b bh => ((trace b).mp bh).1
  let T' : (d.model HZ).Domain := ⟨T,v_subset_mem_l _ d.rank r.property tr⟩
  apply miss
  refine ⟨T',trivial,fun y hy => tr y.val hy,
    (localUBAt_iff_cut_ub HZ d (ZFC.models_zf_l k) (a := T')).mp cert,?_⟩
  let params : Fin 3 → (d.model HZ).Domain := fun j => [x,a,b].get j
  apply (rt_truth_of_full_real_set inc ψ params).mpr
  have same : inc.map ∘ params = args :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  exact (congrArg (Rt_truth_d (M := K) T r.val ψ) same).mpr hit

#print axioms gh_fixed_agreement_of_basis_and_covers
end UltimateL.Intro.RankMarker
