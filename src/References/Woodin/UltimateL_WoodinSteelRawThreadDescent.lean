import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureTowerQuotientTable

/-! Representative descent needs no ambient ultrafilters. The zeroth
row only supplies a large test set; every other row is supplied by the
successor descent data. All sequences below are internal omega sequences. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate OnDropSet / onDropSet_m (P θ T F n A) in M using Z.1 :=
  ⟪(∃ U, rd_entry0_sat_l(n,U,T) ∧ A ∈ U) ∧ ∀ i f g,
    KP.succ0_sat_l(n,i) → rd_entry0_sat_l(i,f,F) → rd_entry0_sat_l(n,g,F) →
    ∀ v ∈ A, Rq_drop_at_d(i,P,θ,f,g,v)⟫

private set_predicate ReadThread / readThread_m (P h F n a) in M :=
  ⟪∃ v f, Fn0_d(n,P,v) ∧ v ⊆ h ∧ rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(v,a,f)⟫

include Z in
theorem steel_descent_excludes_raw_thread (CM : M.Models ZFC) {w P θ T S F : M.Domain}
    (hw : M.IsOmega w) (desc : Rq_desc_reps_d w P θ T S F)
    (start : ∀ n, M.mem n w → (¬ ∃ k, M.mem k n) →
      ∃ U A, Rd_entry_d n U T ∧ M.mem A U) : ¬ Rq_thread_complete_d w P T := by
  intro complete
  let K := ZF.modelsKP Z
  let fFn := fn0_function_l K desc.function
  let ρ : Env M 4 := ⟨fun i => [F,T,θ,P].get i,fun _ => w⟩
  let φ : BinarySchema 4 := {code := closedₛ (onDropSet_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read n A : φ.denote ρ n A ↔ OnDropSet (M:=M) P θ T F n A := readₛ onDropSet_sat_l Z ..
  obtain ⟨B,D,dFn,rows⟩ := ZFC.collect_choice_l I CM φ ρ w (fun n hn => by
    by_cases nz : ∃ k, M.mem k n
    · obtain ⟨i,iw,s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn nz
      obtain ⟨f,_,hif⟩ := desc.function.2.1 i iw
      obtain ⟨g,_,hng⟩ := desc.function.2.1 n hn
      obtain ⟨U,A,hU,au,drop⟩ := desc.drop i n f g s hif hng
      refine ⟨A,(read n A).mpr ⟨⟨U,hU,au⟩,?_⟩⟩
      intro i' f' g' s' hif' hng'
      have eq := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem iw) s s'
      subst i'
      have eqf := fFn.1.2 i f f' hif hif'
      have eqg := fFn.1.2 n g g' hng hng'
      exact eqf ▸ eqg ▸ drop
    · obtain ⟨U,A,nu,au⟩ := start n hn nz
      exact ⟨A,(read n A).mpr ⟨⟨U,nu,au⟩,fun i _ _ s => (nz ⟨i,s.predecessor_mem⟩).elim⟩⟩)
  have row {n A} (na : Rd_entry_d n A D) := (read n A).mp (rows n A na)
  obtain ⟨h,hf,through⟩ := complete B D (fn0_of_function_l K dFn) (fun _ _ h => (row h).1)
  let hFn := fn0_function_l K hf
  have unique {n v v'} (fv : Fn0_d n P v) (fv' : Fn0_d n P v')
      (vh : M.MemberSubset v h) (vh' : M.MemberSubset v' h) : v = v' :=
    ((ds_restrict_iff_l I (fn0_function_l K fv) hFn.1).mpr vh).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l K fv') hFn.1).mpr vh')
  obtainₛ G, gf, law := ⟪n ∈ w ↦ a ∈ θ | ReadThread(P,h,F,n,a)⟫ using I
  case total =>
    intro n hn
    obtain ⟨f,_,nf⟩ := desc.function.2.1 n hn
    obtain ⟨X,xx,fg⟩ := desc.words n f nf
    obtain ⟨v,fn,cut,_⟩ := ds_prefix_l I Z hw hFn hn
    have fv := fn0_of_function_l K fn
    obtain ⟨a,_,va⟩ := fg.2.1 v ((xx v).mpr fv)
    exact ⟨a,v,f,fv,(ds_restrict_iff_l I fn hFn.1).mp cut,nf,va⟩
  case unique =>
    rintro n _ a b ⟨v,f,fv,vh,nf,va⟩ ⟨v',f',fv',vh',nf',vb⟩
    obtain rfl := unique fv fv' vh vh'
    obtain rfl := fFn.1.2 n f f' nf nf'
    obtain ⟨_,_,fg⟩ := desc.words _ _ nf
    exact (fn0_function_l K fg).1.2 _ _ _ va vb
  case bound =>
    rintro n a _ ⟨v,f,_,_,nf,va⟩
    obtain ⟨_,_,fg⟩ := desc.words _ _ nf
    exact (fg.bound_l va).2
  obtain ⟨R,wf,rel⟩ := wf_membership_l Z θ
  refine_balance [wf_no_desc_l, fn0_of_function_l]
  intro n m a b suc na mb
  obtain ⟨v,f,fv,vh,nf,va⟩ := ((law n a).mp na).2
  obtain ⟨u,g,fu,uh,mg,ub⟩ := ((law m b).mp mb).2
  obtain ⟨A,_,ma⟩ := dFn.2.2 m (gf.input_mem_of_pairMember mb)
  obtain ⟨p,pa,fp,ph⟩ := through m A ma
  obtain ⟨q,fq,qp,y,_,z,_,qy,pz,zy⟩ := (row ma).2 n f g suc nf mg p pa
  obtain rfl := unique fp fu ph uh
  have qv := unique fq fv (fun z hz => ph z (qp z hz)) vh
  subst q
  obtain ⟨_,_,ff⟩ := desc.words _ _ nf
  obtain ⟨_,_,fg⟩ := desc.words _ _ mg
  have ya := (fn0_function_l K ff).1.2 _ _ _ qy va
  have zb := (fn0_function_l K fg).1.2 _ _ _ pz ub
  exact (rel b a).mpr ⟨gf.output_mem_of_pairMember mb,gf.output_mem_of_pairMember na,ya ▸ zb ▸ zy⟩

#print axioms steel_descent_excludes_raw_thread
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
