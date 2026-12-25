import UltimateL_Woodin44MSNativeActiveEdges

/-! In N, identify every countable label of the real measured MS system.
A native low certificate uses only the compiled countable candidate
incidence, not a named ordinal comparison or high quotient chart. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.RankMarker
open UltimateL.Woodin44.SectionProfiles
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (u : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate MSNativeCone / msNativeCone_m (w D bits used succ x A L) in N :=
  ⟪A ⊆ w ∧ (∀ i ∈ A, ∀ j ∈ w, MSNativeEdge(D,bits,used,succ,x,i,j) → j ∈ A) ∧
    ∀ i ∈ A, ∀ j ∈ A, rd_entry0_sat_l(j,i,L) ↔ MSNativeEdge(D,bits,used,succ,x,i,j)⟫

set_predicate MSNativeLow / msNativeLow_m (w D bits used succ x i r) in N using I :=
  ⟪∃ A L G, MSNativeCone(w,D,bits,used,succ,x,A,L) ∧ i ∈ A ∧
    Wf_rel_d(A,L) ∧ Wr_d(A,L,G) ∧ rd_entry0_sat_l(i,r,G)⟫

include W Z in
private theorem up_cone {w D bits used succ x A L : N.Domain} {P Q T Pool e : M.Domain}
    (read : ∀ i j, N.mem i w → N.mem j w →
      (MSNativeEdge D bits used succ x i j ↔
        MSCandidateStep (u.map w) P Q T Pool e (u.map x) (u.map i) (u.map j)))
    (cone : MSNativeCone w D bits used succ x A L) :
    M.MemberSubset (u.map A) (u.map w) ∧
      (∀ i j, M.mem i (u.map A) → MSCandidateStep (u.map w) P Q T Pool e (u.map x) i j → M.mem j (u.map A)) ∧
      ∀ i j, M.mem i (u.map A) → M.mem j (u.map A) →
        (Rd_entry_d j i (u.map L) ↔ MSCandidateStep (u.map w) P Q T Pool e (u.map x) i j) := by
  refine ⟨(image_subset_iff_l u.map u.inj u.full).mpr cone.1,?_,?_⟩
  · intro i j ih step
    have jw₀ : M.mem j (u.map w) := by
      obtain ⟨_,_,_,_,_,_,_,rj,_,_⟩ := step
      exact rj.1
    obtain ⟨j₀,jw,rfl⟩ := (u.full w j).mp jw₀
    obtain ⟨i₀,ii,rfl⟩ := (u.full A i).mp ih
    exact u.mem.mpr (cone.2.1 i₀ ii j₀ jw ((read i₀ j₀ (cone.1 _ ii) jw).mpr step))
  · intro i j hi hj
    obtain ⟨i₀,ii,rfl⟩ := (u.full A i).mp hi
    obtain ⟨j₀,jj,rfl⟩ := (u.full A j).mp hj
    exact (image_entry_iff_l u.map u.inj u.full (KP.exists_pair (ZF.modelsKP W)) Z.1 j₀ i₀ L).symm.trans
      ((cone.2.2 i₀ ii j₀ jj).trans (read _ _ (cone.1 _ ii) (cone.1 _ jj)))

/-- Soundness of a completely N-internal label read. The actual
minimum is the image of the N rank, hence countable even in N. -/
theorem ms_native_low_correct {w R D bits used succ x i r : N.Domain} {P Q T Pool e θ C J₀ Λ a : M.Domain}
    (real : Baire_d I w R) (upper : M.IsOmega (u.map w)) (ct : M.IsCardinal J θ)
    (wθ : M.mem (u.map w) θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d (u.map w) P Pool) (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J₀)
    (read : ∀ i j, N.mem i w → N.mem j w → (MSNativeEdge D bits used succ x i j ↔
      MSCandidateStep (u.map w) P Q T Pool e (u.map x) (u.map i) (u.map j)))
    (low : MSNativeLow W w D bits used succ x i r)
    (minimum : MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a) :
    u.map r=a ∧ N.CardinalLessOrEqual I r w := by
  obtain ⟨A,L,G,cone,ii,wf,wr,ir⟩ := low
  obtain ⟨γ,G',oγ,gf,surj,wr'⟩ := wr_exists_l I W wf
  obtain rfl := wr_unique_l I W wf wr' wr
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection W I cone.1
  obtain ⟨h,hi⟩ := ZF.ordinal_image_bound_l I W (real.1.isOrdinal (ZF.modelsKP W)) ⟨k,ki⟩ gf surj
  obtain ⟨aw,cl,ed⟩ := up_cone W Z u read cone
  have gr := true_rank_image Z W u gf wr'
  have im := KP.kp_function_from_to_image_l (ZF.modelsKP W) K u.map u.inj u.full gf
  have small : M.CardinalLessOrEqual J (u.map γ) (u.map w) := ⟨u.map h,image_injection_l u.map u.inj u.full hi⟩
  have og := (image_ordinal_kp_iff_l u.map u.inj u.full (ZF.modelsKP W) K).mp oγ
  have ir' := (image_entry_iff_l u.map u.inj u.full (KP.exists_pair (ZF.modelsKP W)) Z.1 _ _ _).mp ir
  obtain ⟨f,sol,ia⟩ := minimum.1
  obtain ⟨g,gs,rank,_⟩ := ms_cone_exact_solution Z upper ct wθ oΛ pool charts aw cl ed gr im small og sol
  have le := ms_cone_true_rank_lower Z upper ct wθ oΛ pool charts aw ed gr im small og sol _ _ _ ir' ia
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection W I (oγ.transitive.memberSubset (gf.output_mem_of_pairMember ir))
  exact ⟨le.elim id (fun lt => (minimum.2 (u.map r) lt ⟨g,gs,rank _ _ ir'⟩).elim),
    ZF.exists_compositionInjection W I li hi⟩

/-- Conversely a genuine small solution value yields an original
certificate. Only its sublevel set of NATURAL indices is transferred,
by common reals; the solution and the charts may both be nonnative. -/
theorem ms_native_low_complete {w R D bits used succ x i : N.Domain} {P Q T Pool e θ C J₀ Λ a : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (u.map w) (u.map R)) (ct : M.IsCardinal J θ)
    (wθ : M.mem (u.map w) θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d (u.map w) P Pool) (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J₀)
    (read : ∀ i j, N.mem i w → N.mem j w → (MSNativeEdge D bits used succ x i j ↔
      MSCandidateStep (u.map w) P Q T Pool e (u.map x) (u.map i) (u.map j)))
    (minimum : MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a)
    (small : M.CardinalLessOrEqual J a (u.map w)) :
    ∃ r : N.Domain, MSNativeLow W w D bits used succ x i r ∧ u.map r=a := by
  obtain ⟨f,sol,ia⟩ := minimum.1
  have ff := fn0_function_l K sol.1
  have ao := oΛ.mem (ff.output_mem_of_pairMember ia)
  let w' := u.map w
  obtainₛ A₁,ar := ⟪k ∈ w' | ∃ b ∈ Λ, rd_entry0_sat_l(k,b,f) ∧ (b=a ∨ b ∈ a)⟫
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  obtain ⟨_,_,A,eq⟩ := gh_subset_of_countable_same_reals W Z u real upper
    (show N.CardinalLessOrEqual I w w from ⟨id,bi⟩)
    (show M.MemberSubset A₁ (u.map w) from fun k h => ((ar k).mp h).1)
  subst A₁
  have aw : N.MemberSubset A w := (image_subset_iff_l u.map u.inj u.full).mp (fun k h => ((ar k).mp h).1)
  have ii := u.mem.mp ((ar (u.map i)).mpr
    ⟨ff.input_mem_of_pairMember ia,a,ff.output_mem_of_pairMember ia,ia,.inl rfl⟩)
  have desc {k j} (kA : M.mem k (u.map A)) (edge : MSCandidateStep (u.map w) P Q T Pool e (u.map x) k j)
      {b d} (kb : Rd_entry_d k b f) (jd : Rd_entry_d j d f) : M.mem d b := by
    obtain ⟨_,b₀,_,kb₀,le⟩ := (ar k).mp kA
    obtain rfl := ff.1.2 k b₀ b kb₀ kb
    have bs := le.elim (fun eq => eq ▸ small) (fun lt => ms_countable_subset Z (ao.transitive.memberSubset lt) small)
    obtain ⟨t,t',n,m,U,V,ru,rv,sn,sub⟩ := edge
    exact (ms_ready_step_iff Z upper.1 ct.1 pool charts ru rv sn sub
      (ms_countable_below_card Z ct wθ (oΛ.mem (ff.output_mem_of_pairMember kb)) bs) bs).mp
      (sol.2.2 t t' n m U V k j ru rv sn sub _ _ kb jd)
  have closed {k j} (kA : M.mem k (u.map A))
      (edge : MSCandidateStep (u.map w) P Q T Pool e (u.map x) k j) : M.mem j (u.map A) := by
    have jw : M.mem j (u.map w) := by
      obtain ⟨_,_,_,_,_,_,_,rj,_,_⟩ := edge
      exact rj.1
    obtain ⟨d,dΛ,jd⟩ := ff.2.2 j jw
    obtain ⟨_,b,_,kb,le⟩ := (ar k).mp kA
    have db := desc kA edge kb jd
    exact (ar j).mpr ⟨jw,d,dΛ,jd,.inr (le.elim (fun eq => eq ▸ db) (fun lt => ao.transitive b lt d db))⟩
  obtainₛ L,_rel,edges := ⟪j,k ∈ A | MSNativeEdge(D,bits,used,succ,x,k,j)⟫ using I
  have cone : MSNativeCone w D bits used succ x A L :=
    ⟨aw,fun k ka j jw h => u.mem.mp (closed (u.mem.mpr ka) ((read _ _ (aw _ ka) jw).mp h)),
     fun k ka j ja => (edges j k).trans ⟨fun h => h.2.2,fun h => ⟨ja,ka,h⟩⟩⟩
  obtain ⟨_,_,ed⟩ := up_cone W Z u read cone
  have wf' : Wf_rel_d (u.map A) (u.map L) := by
    intro B sub ne
    obtainₛ Values,vr := ⟪v ∈ Λ | ∃ k ∈ B, rd_entry0_sat_l(k,v,f)⟫
    obtain ⟨k,kB⟩ := ne
    obtain ⟨b,bΛ,kb⟩ := ff.2.2 k ((ar k).mp (sub k kB)).1
    obtain ⟨d,dV,least⟩ := KP.mem_minimal_exists_d K ⟨b,(vr b).mpr ⟨bΛ,k,kB,kb⟩⟩
    obtain ⟨_,j,jB,jd⟩ := (vr d).mp dV
    refine ⟨j,jB,?_⟩
    intro l lB lj
    obtain ⟨z,zΛ,lz⟩ := ff.2.2 l ((ar l).mp (sub l lB)).1
    exact least z ((vr z).mpr ⟨zΛ,l,lB,lz⟩) (desc (sub j jB) ((ed j l (sub j jB) (sub l lB)).mp lj) jd lz)
  have wf := wf_of_full_image Z W u wf'
  obtain ⟨γ,G,_,gf,_,wr⟩ := wr_exists_l I W wf
  obtain ⟨r,_,ir⟩ := gf.2.2 i ii
  have low : MSNativeLow W w D bits used succ x i r := ⟨A,L,G,cone,ii,wf,wr,ir⟩
  exact ⟨r,low,(ms_native_low_correct W Z u real upper.1 ct wθ oΛ pool charts read low minimum).1⟩

/-- Exact countability criterion, uniform over the same original real x
and coordinate i. If the chart minimum is uncountable, there is NO
original low certificate; this is not evidence for comparing two
uncountable minima by their codes. -/
theorem ms_original_countable_minimum_iff {w R D bits used succ x i : N.Domain} {P Q T Pool e θ C J₀ Λ a : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (u.map w) (u.map R)) (ct : M.IsCardinal J θ)
    (wθ : M.mem (u.map w) θ) (oΛ : M.IsOrdinal Λ)
    (pool : Rq_measure_pool_d (u.map w) P Pool) (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J₀)
    (read : ∀ i j, N.mem i w → N.mem j w → (MSNativeEdge D bits used succ x i j ↔
      MSCandidateStep (u.map w) P Q T Pool e (u.map x) (u.map i) (u.map j)))
    (minimum : MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a) :
    (∃ r, MSNativeLow W w D bits used succ x i r) ↔ M.CardinalLessOrEqual J a (u.map w) := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨eq,k,ki⟩ := ms_native_low_correct W Z u real upper.1 ct wθ oΛ pool charts read h minimum
    exact eq ▸ ⟨u.map k,image_injection_l u.map u.inj u.full ki⟩
  · intro small
    obtain ⟨r,h,_⟩ := ms_native_low_complete W Z u real upper ct wθ oΛ pool charts read minimum small
    exact ⟨r,h⟩

#print axioms ms_native_low_complete
#print axioms ms_original_countable_minimum_iff
#print axioms ms_native_low_correct
end UltimateL.Woodin44.MSCandidate
