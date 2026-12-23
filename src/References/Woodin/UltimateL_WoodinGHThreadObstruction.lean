import UltimateL_WoodinGHRankLabels

/-! # No descending sequence of quotient labels along a complete thread

This argument only uses DC, even for the choice of representatives.
It needs neither the well-orderability of the space of representatives
nor an external sequence through the internal natural numbers. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ P N I C F Y t : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d J ω)
  (nf : Fn0_d ω I N) (rows : ∀ n U, Rd_entry_d n U N →
    ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U)

set_predicate GhDropTest / ghDropTest_m (P κ N F m A) in M :=
  ⟪(∃ V, rd_entry0_sat_l(m,V,N) ∧ A ∈ V) ∧
    ∀ n f g, Formula.satisfies_isSuccessor_iff(m,n) → rd_entry0_sat_l(n,f,F) →
      rd_entry0_sat_l(m,g,F) → ∀ v ∈ A, Rq_drop_at_d(n,P,κ,f,g,v)⟫

include hw dc nf rows in
theorem gh_drop_tests (desc : Rq_desc_reps_d ω P κ N C F) :
    ∃ H L, Fn0_d ω H L ∧ ∀ m A, Rd_entry_d m A L → GhDropTest (M := M) P κ N F m A := by
  let φ : BinarySchema 4 := ⟨closedₛ ghDropTest_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [F,N,κ,P].get i,fun _ => ω⟩
  have sat m A : φ.denote ρ m A ↔ GhDropTest P κ N F m A := by
    simp only [φ,schema_read,ghDropTest_sat_l Z.1]
    rfl
  have make m (mw : M.mem m ω) : ∃ A, φ.denote ρ m A := by
    by_cases ne : ∃ n, M.mem n m
    · obtain ⟨n,nw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ne
      obtain ⟨f,_,nF⟩ := desc.function.2.1 n nw
      obtain ⟨g,_,mF⟩ := desc.function.2.1 m mw
      obtain ⟨V,A,mV,av,lt⟩ := desc.drop n m f g suc nF mF
      refine ⟨A,(sat m A).mpr ⟨⟨V,mV,av⟩,?_⟩⟩
      intro i h k si ih mk
      obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem nw) suc si
      obtain rfl := (fn0_function_l K desc.function).1.2 _ _ _ nF ih
      obtain rfl := (fn0_function_l K desc.function).1.2 _ _ _ mF mk
      exact lt
    · obtain ⟨V,_,mV⟩ := nf.2.1 m mw
      obtain ⟨X,_,v⟩ := rows m V mV
      exact ⟨X,(sat m X).mpr ⟨⟨V,mV,v.2.1⟩,fun n _ _ s => (ne ⟨n,s.predecessor_mem⟩).elim⟩⟩
  obtain ⟨H,L,lf,read⟩ := gh_countable_collect Z hw dc φ ρ make
  exact ⟨H,L,lf,fun m A ma => (sat m A).mp (read m A ma)⟩

include hw dc nf rows in
theorem gh_complete_no_representatives (complete : Rq_thread_complete_d ω P N)
    (desc : Rq_desc_reps_d ω P κ N C F) : False := by
  obtain ⟨H,L,lf,tests⟩ := gh_drop_tests Z hw dc nf rows desc
  obtain ⟨w,wf,thread⟩ := complete H L lf (fun m A ma => (tests m A ma).1)
  obtainₛ R,h := ⟪x ∈ κ | ∃ n f s, rd_entry0_sat_l(n,f,F) ∧ Fn0_d(n,P,s) ∧
    s ⊆ w ∧ rd_entry0_sat_l(s,x,f)⟫
  have ne : ∃ x, M.mem x R := by
    obtain ⟨n,_,nw⟩ := hw.1.1
    obtain ⟨f,_,nf'⟩ := desc.function.2.1 n nw
    obtain ⟨X,xs,ff⟩ := desc.words n f nf'
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K wf) nw
    have sn := fn0_of_function_l K sf
    obtain ⟨x,xk,sx⟩ := ff.2.1 s ((xs s).mpr sn)
    exact ⟨x,(h x).mpr ⟨xk,n,f,s,nf',sn,(ds_restrict_iff_l J sf (fn0_function_l K wf).1).mp cut,sx⟩⟩
  obtain ⟨x,xr,min⟩ := KP.mem_minimal_exists_d K ne
  obtain ⟨_,n,f,s,nf',sf,sw,sx⟩ := (h x).mp xr
  obtain ⟨m,suc,mw⟩ := hw.1.2 n (desc.function.bound_l nf').1
  obtain ⟨g,_,mg⟩ := desc.function.2.1 m mw
  obtain ⟨A,_,ma⟩ := lf.2.1 m mw
  obtain ⟨v,va,vf,vw⟩ := thread m A ma
  obtain ⟨u,uf,uv,y,_,z,zk,uy,vz,zy⟩ := (tests m A ma).2 n f g suc nf' mg v va
  have same := ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K wf).1).mpr
    (fun p hp => vw p (uv p hp))).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K wf).1).mpr sw)
  subst u
  obtain ⟨_,_,ff⟩ := desc.words n f nf'
  exact min z ((h z).mpr ⟨zk,m,g,v,mg,vf,vw,vz⟩) ((fn0_function_l K ff).1.2 s y x uy sx ▸ zy)

set_predicate GhChosenLabel / ghChosenLabel_m (P κ N t n f) in M using Z, Z.1 :=
  ⟪∃ U a, rd_entry0_sat_l(n,U,N) ∧ rd_entry0_sat_l(n,a,t) ∧ ghLabel_sat_l(n,P,κ,U,f,a)⟫

include hw dc nf rows in
theorem gh_complete_no_labels (coh : Td_coherent_tower_d P N)
    (complete : Rq_thread_complete_d ω P N) (tf : Fn0_d ω Y t)
    (steps : ∀ n m U V a b, M.SuccessorOf m n → Rd_entry_d n U N → Rd_entry_d m V N →
      Rd_entry_d n a t → Rd_entry_d m b t → GhLabelDrop n m P κ U V a b) : False := by
  let φ : BinarySchema 4 := ⟨closedₛ ghChosenLabel_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [t,N,κ,P].get i,fun _ => ω⟩
  have sat n f : φ.denote ρ n f ↔ GhChosenLabel P κ N t n f := by
    simp only [φ,schema_read,ghChosenLabel_sat_l Z]
    rfl
  obtain ⟨C,F,ff,h⟩ := gh_countable_collect Z hw dc φ ρ (by
    intro n nw
    obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
    obtain ⟨U,_,nu⟩ := nf.2.1 n nw
    obtain ⟨V,_,mv⟩ := nf.2.1 m mw
    obtain ⟨a,_,na⟩ := tf.2.1 n nw
    obtain ⟨b,_,mb⟩ := tf.2.1 m mw
    obtain ⟨f,_,_,fa,_⟩ := steps n m U V a b suc nu mv na mb
    exact ⟨f,(sat n f).mpr ⟨U,a,nu,na,fa⟩⟩)
  have read n f nf' := (sat n f).mp (h n f nf')
  have filter n U (nu : Rd_entry_d n U N) X (xs : Rq_words_d n P X) :
      IsFilter_d (ℳ := M) X U := by
    obtain ⟨D,ds,du⟩ := rows n U nu
    exact (Z.1.eq_of_same_members D X fun v => (ds v).trans (xs v).symm) ▸ du
  refine gh_complete_no_representatives Z hw dc nf rows complete (κ := κ) ⟨ff,?_,?_⟩
  · intro n f nf'
    obtain ⟨_,_,_,_,fa⟩ := read n f nf'
    exact gh_label_function Z fa
  · intro n m f g suc nF mF
    obtain ⟨U,a,nu,na,fa⟩ := read n f nF
    obtain ⟨V,b,mv,mb,gb⟩ := read m g mF
    have proj := coh n m U V nu mv (fun i hi => (suc i).mpr (.inl hi))
    obtain ⟨B,bv,drop⟩ := gh_label_drop_congr Z proj (filter n U nu) (filter m V mv)
      (steps n m U V a b suc nu mv na mb) fa gb
    exact ⟨V,B,mv,bv,drop⟩

#print axioms gh_drop_tests
#print axioms gh_complete_no_representatives
#print axioms gh_complete_no_labels
end UltimateL.Intro.RankMarker
