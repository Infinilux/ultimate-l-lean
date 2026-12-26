import UltimateL_WoodinSteelLoadedReps
import UltimateL_WoodinSteelRawThreadDescent

/-! Negative soundness for the mixed checks on an arbitrary ambient
real. The rows are only raw copies, not assumed to be ambient measures. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (CN : N.Models ZFC) (e : FullMap M N)
local_alias "W" => ZFC.models_zf_l CN
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private set_predicate FollowingRep / followingRep_m (w P Q T pool idx J tower x f n g) in N :=
  ⟪∃ t i U a, Rq_ready_d(w,P,Q,T,pool,idx,w,x,t,n,U,i) ∧ t ⊆ tower ∧
    rd_entry0_sat_l(n,U,tower) ∧ rd_entry0_sat_l(i,a,f) ∧ Rq_label_value_d(J,U,g,a)⟫

include Z CN in
/-- A full assignment passing the checked native quotient tests is
incompatible with any countably complete measured tower for this real,
even when the tower and the real are both new. -/
theorem steel_mixed_checks_exclude_measured {w P Q T U₀ θ C J Λ : M.Domain} {V idx x f L : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (words : Fseq_space_d K (e.map w) V L) (index : N.IsSetFunctionFromTo K idx L (e.map w))
    (ff : Fn0_d (e.map w) (e.map Λ) f)
    (checks : Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map θ) (e.map J) (e.map w) x f) :
    ¬ Td_measured_projection_d (e.map w) (e.map P) (e.map Q) (e.map T) V x := by
  rintro ⟨tower,fn,sections,coh,complete⟩
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  have cand : Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x tower :=
    ⟨fun n U nu => sections n (fn.bound_l nu).1,coh⟩
  obtain ⟨B,_,nodes,path⟩ := rq_candidates_l W wN words (P:=e.map P) (Q:=e.map Q) (D:=e.map T) (x:=x)
  have branch := (path tower fn).mpr cand
  let tf := fn0_function_l k fn
  let ρ : Env N 10 := ⟨fun i => [f,x,tower,e.map J,idx,V,e.map T,e.map Q,e.map P,e.map w].get i,fun _ => f⟩
  let φ : BinarySchema 10 := {code := closedₛ (followingRep_m (.bound 11) (.bound 10) (.bound 9)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read n g : φ.denote ρ n g ↔ FollowingRep (N:=N) (e.map w) (e.map P) (e.map Q) (e.map T) V idx
      (e.map J) tower x f n g := readₛ followingRep_sat_l W.1 ..
  obtain ⟨S,F,fF,graph⟩ := ZFC.collect_choice_l K CN φ ρ (e.map w) (fun n hn => by
    obtain ⟨m,su,mw⟩ := wN.1.2 n hn
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l K W wN tf mw
    have tl := (words t).mpr ⟨m,mw,ft⟩
    have tt := (ds_restrict_iff_l K ft tf.1).mp cut
    have tc := ((nodes t).mp (branch t tl tt)).2
    obtain ⟨i,iw,ti⟩ := index.2.2 t tl
    obtain ⟨U,uv,nu⟩ := fn.2.1 n hn
    have r : Rq_ready_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map w) x t n U i :=
      ⟨iw,ti,m,mw,su,fn0_of_function_l k ft,(cut.2 n U).mpr ⟨su.predecessor_mem,nu⟩,tc⟩
    obtain ⟨a,_,ia⟩ := ff.2.1 i iw
    have ba := checks.1 t n U i r a ia
    obtain ⟨U₀,uU,rfl⟩ := (e.full _ _).mp (sub _ uv)
    obtain ⟨g,ga⟩ := steel_mixed_rank_representative Z W e chart uU ba
    exact ⟨g,(read n g).mpr ⟨t,i,e.map U₀,a,r,tt,nu,ia,ga⟩⟩)
  have row {n g} (ng : Rd_entry_d n g F) := (read n g).mp (graph n g ng)
  have desc : Rq_desc_reps_d (e.map w) (e.map P) (e.map θ) tower S F := by
    refine ⟨fn0_of_function_l k fF,?_,?_⟩
    · intro n g ng
      obtain ⟨t,i,U,a,r,_,_,_,ga⟩ := row ng
      exact steel_loaded_rep_typed Z W e hw inh chart sub fx r ga
    · intro n m g g' su ng mg
      obtain ⟨t,i,U,a,r,tt,_,ia,ga⟩ := row ng
      obtain ⟨t',j,U',b,r',tt',mv,jb,gb⟩ := row mg
      have r₀ := r
      have r₁ := r'
      obtain ⟨_,_,l,_,sl,ft,_,_⟩ := r₀
      obtain ⟨_,_,l',_,sl',ft',_,_⟩ := r₁
      have eq := sl.eq W.1 su
      subst l
      have lk : N.MemberSubset m l' := fun z zm => (sl' z).mpr (.inl zm)
      have ft₀ := fn0_function_l k ft
      have ft₁ := fn0_function_l k ft'
      have tt₀ := ds_prefix_mono_l K ft₀ ft₁.1 ((ds_restrict_iff_l K ft₀ tf.1).mpr tt)
        ((ds_restrict_iff_l K ft₁ tf.1).mpr tt') lk
      have step := checks.2 t t' n m U U' i j r r' su tt₀ a b ia jb
      obtain ⟨A,av,drop⟩ := steel_loaded_rep_drop Z W e hw inh chart sub fx r r' su tt₀ ga gb step
      exact ⟨U',A,mv,av,drop⟩
  have start (n : N.Domain) (nw : N.mem n (e.map w)) : ∃ U A, Rd_entry_d n U tower ∧ N.mem A U := by
    obtain ⟨A,U,_,_,nu,au,_⟩ := sections n nw
    exact ⟨U,A,nu,au⟩
  exact (steel_descent_excludes_raw_thread W CN wN desc (fun n nw _ => start n nw)) complete


include Z CN in
/-- Choose one testing tree before the next universe. Its projection on
each new real excludes the raw measured positive projection in every
outer ZFC model. No exhaustion of the complement is asserted. -/
theorem steel_mixed_tree_excludes_measured_after_copy {w P Q T U₀ θ C J Λ : M.Domain}
    {V idx Y A L : N.Domain} (hw : M.IsOmega w) (inh : ∃ y, M.mem y P)
    (chart : Rq_pool_quotients_d Z w P θ U₀ C J) (sub : N.MemberSubset V (e.map U₀))
    (words : Fseq_space_d K (e.map w) V L) (index : N.IsSetFunctionFromTo K idx L (e.map w))
    (pair : N.IsCartesianProduct K Y (e.map w) (e.map Λ)) (space : Fseq_space_d K (e.map w) Y A) :
    ∃ S, Tree_d A S ∧ ∀ {B : Structure.{z}} (CB : B.Models ZFC) (a : FullMap N B),
      let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))
      ∀ x, Fn0_d (a.map (e.map w)) (a.map (e.map w)) x →
        (Tp_projection_d I (a.map (e.map w)) (a.map (e.map w)) (a.map Y) (a.map A) (a.map S) x ↔
          ∃ f, Fn0_d (a.map (e.map w)) (a.map (e.map Λ)) f ∧ Rq_checks_d (a.map (e.map w)) (a.map (e.map P))
            (a.map (e.map Q)) (a.map (e.map T)) (a.map V) (a.map idx) (a.map (e.map θ)) (a.map (e.map J))
            (a.map (e.map w)) x f) ∧
        (Tp_projection_d I (a.map (e.map w)) (a.map (e.map w)) (a.map Y) (a.map A) (a.map S) x →
          ¬ Td_measured_projection_d (a.map (e.map w)) (a.map (e.map P))
            (a.map (e.map Q)) (a.map (e.map T)) (a.map V) x) := by
  obtain ⟨S,ts,interpret⟩ := steel_mixed_tree_after_full_copy Z W e (T:=T) (Q:=Q) (idx:=idx)
    hw inh chart sub pair space
  refine ⟨S,ts,?_⟩
  intro B CB a I x fx
  let ZB := ZFC.models_zf_l CB
  have eq := interpret ZB a x fx
  refine ⟨eq,?_⟩
  intro path
  obtain ⟨f,ff,checked⟩ := eq.mp path
  have wN := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have wB := image_omega_kp_l a.map a.inj a.full W (ZF.modelsKP ZB) wN
  have ws := image_fseq_l W ZB a.map a.inj a.full wN wB words
  have ix := image_function_l (hEN:=ZB.1) (hPN:=KP.exists_pair (ZF.modelsKP ZB)) a.map a.inj a.full index
  exact steel_mixed_checks_exclude_measured Z CB (e.composed a) hw inh chart
    ((image_subset_iff_l a.map a.inj a.full).mpr sub) fx ws ix ff checked

#print axioms steel_mixed_tree_excludes_measured_after_copy

#print axioms steel_mixed_checks_exclude_measured
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
