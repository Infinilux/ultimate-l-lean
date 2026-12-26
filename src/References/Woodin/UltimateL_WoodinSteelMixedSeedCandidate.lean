import UltimateL_WoodinSteelLoadedReps
import UltimateL_WoodinSteelAbsoluteSeedDescent

/-! Mixed checks along a merely candidate tower provide actual descending representatives from one bounded ground alphabet. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (CN : N.Models ZFC) (e : FullMap M N)
local_alias "W" => ZFC.models_zf_l CN
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private set_predicate SeedRepChoice / seedRepChoice_m (w P Q T pool idx J tower x f n g) in N :=
  ⟪∃ t i U a, Rq_ready_d(w,P,Q,T,pool,idx,w,x,t,n,U,i) ∧ t ⊆ tower ∧
    rd_entry0_sat_l(n,U,tower) ∧ rd_entry0_sat_l(i,a,f) ∧ Rq_label_value_d(J,U,g,a)⟫

private theorem chart_representatives_bounded {J R U g a : N.Domain} (tr : N.TransitiveSet R) (jr : N.mem J R)
    (val : Rq_label_value_d J U g a) : N.mem g R := by
  obtain ⟨c,X,B,δ,q,⟨p,pc,pj⟩,cd,s,gs,sq⟩ := val
  have cr := (pc.mem_l N tr (tr J jr p pj)).2
  have qr := (cd.mem_l tr cr).2.2.2
  exact (gs.mem_l N tr (tr q qr s sq)).1

include Z CN in
theorem steel_mixed_candidate_descends {w P Q T U₀ θ C J Λ R : M.Domain} {V idx x f L tower : N.Domain}
    (tr : M.TransitiveSet R) (jr : M.mem J R) (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (sub : N.MemberSubset V (e.map U₀)) (fx : Fn0_d (e.map w) (e.map w) x)
    (words : Fseq_space_d K (e.map w) V L) (index : N.IsSetFunctionFromTo K idx L (e.map w))
    (ff : Fn0_d (e.map w) (e.map Λ) f)
    (fn : Fn0_d (e.map w) V tower)
    (cand : Rq_candidate_d (e.map w) (e.map P) (e.map Q) (e.map T) x tower)
    (checks : Rq_checks_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map θ) (e.map J) (e.map w) x f) :
    ∃ reps, Rq_desc_reps_d (e.map w) (e.map P) (e.map θ) tower (e.map R) reps := by
  let k := ZF.modelsKP W
  have wN := image_omega_kp_l e.map e.inj e.full Z k hw
  obtain ⟨B,_,nodes,path⟩ := rq_candidates_l W wN words (P:=e.map P) (Q:=e.map Q) (D:=e.map T) (x:=x)
  have branch := (path tower fn).mpr cand
  let tf := fn0_function_l k fn
  let ρ : Env N 10 := ⟨fun i => [f,x,tower,e.map J,idx,V,e.map T,e.map Q,e.map P,e.map w].get i,fun _ => f⟩
  let φ : BinarySchema 10 := {code := closedₛ (seedRepChoice_m (.bound 11) (.bound 10) (.bound 9)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read n g : φ.denote ρ n g ↔ SeedRepChoice (N:=N) (e.map w) (e.map P) (e.map Q) (e.map T) V idx
      (e.map J) tower x f n g := readₛ seedRepChoice_sat_l W.1 ..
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
  have bound {n g} (ng : Rd_entry_d n g F) : N.mem g (e.map R) := by
    obtain ⟨_,_,_,_,_,_,_,_,ga⟩ := row ng
    exact chart_representatives_bounded (image_transitive_l e.map e.full tr) (e.mem.mpr jr) ga
  exact ⟨F,⟨desc.function.retarget_l (fun _ _ ng => bound ng),desc.words,desc.drop⟩⟩

include Z CN in
/-- No simultaneous mixed label assignment and copied seed branch is
possible once the latter's finite tower is a candidate. No outer
joint-completeness assumption is used. The native chart need not belong
to the ambient model as an actual quotient chart. -/
theorem steel_checks_exclude_seed_candidate {D : Structure.{z}} (CD : D.Models ZFC)
    (j : FullMap M D) (d : FullMap D N)
    {w P Q T U₀ θ C J Λ : M.Domain} {H F i : D.Domain} {V idx x ℓ L tower f : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J)
    (positive : ∀ f, Fn0_d (j.map w) H f → ∃ t, Rq_thread_complete_d (j.map w) (j.map P) t ∧
      ∀ n v, D.mem n (j.map w) → SeedAt (M:=D) H F i f n v → Rd_entry_d n v t)
    (sub : N.MemberSubset V (d.map (j.map U₀))) (fx : Fn0_d (d.map (j.map w)) (d.map (j.map w)) x)
    (words : Fseq_space_d K (d.map (j.map w)) V L) (index : N.IsSetFunctionFromTo K idx L (d.map (j.map w)))
    (ff : Fn0_d (d.map (j.map w)) (d.map H) f) (fl : Fn0_d (d.map (j.map w)) (d.map (j.map Λ)) ℓ)
    (fn : Fn0_d (d.map (j.map w)) V tower)
    (seed : ∀ n v, Rd_entry_d n v tower → SeedAt (M:=N) (d.map H) (d.map F) (d.map i) f n v)
    (cand : Rq_candidate_d (d.map (j.map w)) (d.map (j.map P)) (d.map (j.map Q)) (d.map (j.map T)) x tower) :
    ¬ Rq_checks_d (d.map (j.map w)) (d.map (j.map P)) (d.map (j.map Q)) (d.map (j.map T))
      V idx (d.map (j.map θ)) (d.map (j.map J)) (d.map (j.map w)) x ℓ := by
  intro check
  obtain ⟨R,tr,jr,_⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z J
  obtain ⟨q,desc⟩ := steel_mixed_candidate_descends Z CN (j.composed d) tr jr hw inh chart sub fx
    words index fl fn cand check
  let ZD := ZFC.models_zf_l CD
  have wd := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZD) hw
  apply steel_no_new_seed_descent ZD W d CD wd positive (R:=j.map R) ff desc.function
  constructor
  · intro n g ng
    obtain ⟨v,_,nv⟩ := fn.2.1 n (desc.function.bound_l ng).1
    obtain ⟨A,v',_,_,nv',av',_⟩ := cand.1 n v nv
    exact ⟨desc.words n g ng,v',A,seed n v' nv',av'⟩
  · intro n m g g' suc ng mg
    obtain ⟨v,A,mv,av,drop⟩ := desc.drop n m g g' suc ng mg
    exact ⟨v,A,seed m v mv,av,drop⟩

#print axioms steel_checks_exclude_seed_candidate
#print axioms steel_mixed_candidate_descends
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
