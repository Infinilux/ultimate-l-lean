import UltimateL_Woodin44MSConeDominance
/-! Native sufficient comparison for high MS labels. The original
model checks inclusion of active candidate cones using the returned
real-coded tables; the proof works even if the cones are ill-founded.
It does not assert the converse or wellorderability of this finer
native equivalence. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem ms_inactive_minimum_zero {w P Q T Pool e θ J Λ x f i a : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal Λ)
    (fx : MSSolution w P Q T Pool e θ J Λ x f) (ia : Rd_entry_d i a f)
    (ma : MSMinimumAt w P Q T Pool e θ J Λ x i a)
    (inactive : ∀ t n U, ¬ Rq_ready_d w P Q T Pool e w x t n U i) :
    ∀ z, ¬ M.mem z a := by
  obtain ⟨z,empty,zw⟩ := hw.1.1
  have aΛ := (fx.1.bound_l ia).2
  have zo := Structure.IsOrdinal.of_no_members empty
  have zΛ : M.mem z Λ := by
    rcases KP.ordinal_trichotomy_l K zo (ord.mem aΛ) with eq|lt|gt
    · exact eq.symm ▸ aΛ
    · exact ord.transitive a aΛ z lt
    · exact (empty a gt).elim
  have iw := (fx.1.bound_l ia).1
  obtainₛ (point) h,hf,read := ⟪j ∈ w ↦ b ∈ Λ |
    (j = i ∧ b = z) ∨ (¬ j = i ∧ rd_entry0_sat_l(j,b,f))⟫ using I
  case value =>
    intro j jw
    by_cases eq : j=i
    · exact ⟨z,zΛ,.inl ⟨eq,rfl⟩,fun _ p => p.elim And.right (fun hp => (hp.1 eq).elim) |>.symm⟩
    · obtain ⟨b,bΛ,jb⟩ := fx.1.2.1 j jw
      refine ⟨b,bΛ,.inr ⟨eq,jb⟩,fun c p => ?_⟩
      exact p.elim (fun hp => (eq hp.1).elim) (fun hp => (fn0_function_l K fx.1).1.2 j b c jb hp.2)
  have unchanged {j b} (jb : Rd_entry_d j b h) (ji : j≠i) : Rd_entry_d j b f :=
    ((read j b).mp jb).2.elim (fun eq => (ji eq.1).elim) And.right
  have sol : MSSolution w P Q T Pool e θ J Λ x h := by
    refine ⟨fn0_of_function_l K hf,?_,?_⟩
    · intro t n U j r b jb
      have ne : j≠i := fun eq => inactive t n U (eq ▸ r)
      exact fx.2.1 t n U j r b (unchanged jb ne)
    · intro t t' n m U V j l r r' succ sub b c jb lc
      have ne : j≠i := fun eq => inactive t n U (eq ▸ r)
      have ne' : l≠i := fun eq => inactive t' m V (eq ▸ r')
      exact fx.2.2 t t' n m U V j l r r' succ sub b c (unchanged jb ne) (unchanged lc ne')
  have iz := (read i z).mpr ⟨iw,.inl ⟨rfl,rfl⟩⟩
  rcases KP.ordinal_trichotomy_l K (ord.mem aΛ) zo with eq|lt|gt
  · exact eq.symm ▸ empty
  · exact (empty a lt).elim
  · exact (ma.2 z gt ⟨h,sol,iz⟩).elim

variable {N : Structure.{0}} (W : N.Models ZF) (u : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate NativeConeLe / nativeConeLe_m (w D C A i x y) in N :=
  ⟪∀ j ∈ w, rd_entry0_sat_l(i,j,A) → NativeCandidate(D,C,x,j) → NativeCandidate(D,C,y,j)⟫

/-- A uniform original-model formula gives genuinely valid comparisons
on all covered pairs, including unused measurement indices. The
returned finite concentration and full prefix tables are the only
original-model information used. -/
theorem native_ms_cone_le {w D B A x y i : N.Domain}
    {P Q T Pool L e θ C J' Λ f g a b : M.Domain}
    (hw : M.IsOmega (u.map w)) (ord : M.IsOrdinal Λ)
    (number : M.IsSetInjectionFromTo I e L (u.map w))
    (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J')
    (fx : MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map x) f)
    (gy : MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map y) g)
    (ia : Rd_entry_d (u.map i) a f) (ib : Rd_entry_d (u.map i) b g)
    (ma : MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map x) (u.map i) a)
    (mb : MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map y) (u.map i) b)
    (cand : ∀ j : N.Domain, N.mem j w → ∀ t, Rd_entry_d t (u.map j) e →
      (NativeCandidate D B x j ↔ Rq_candidate_d (u.map w) P Q T (u.map x) t) ∧
      (NativeCandidate D B y j ↔ Rq_candidate_d (u.map w) P Q T (u.map y) t))
    (pref : ∀ j : N.Domain, ∀ t v, Rd_entry_d t (u.map i) e → Rd_entry_d v (u.map j) e →
      (Rd_entry_d i j A ↔ M.MemberSubset t v))
    (dominates : NativeConeLe w D B A i x y) :
    a=b ∨ M.mem a b := by
  by_cases haveRoot : ∃ t, Rd_entry_d t (u.map i) e
  · obtain ⟨t₀,ti⟩ := haveRoot
    apply ms_cone_minimum_le Z ord number ti charts fx gy ia ib ma
    intro t n U j r sub
    obtain ⟨jw,tj,l,lw,ls,tf,nU,ca⟩ := r
    obtain ⟨j₀,jw₀,rfl⟩ := (u.full w j).mp jw
    have law := cand j₀ jw₀ t tj
    have ij := (pref j₀ t₀ t ti tj).mpr sub
    have cay := law.2.mp (dominates j₀ jw₀ ij (law.1.mpr ca))
    exact ⟨u.mem.mpr jw₀,tj,l,lw,ls,tf,nU,cay⟩
  · have ax := ms_inactive_minimum_zero Z hw ord fx ia ma (fun t n U r => haveRoot ⟨t,r.2.1⟩)
    have by' := ms_inactive_minimum_zero Z hw ord gy ib mb (fun t n U r => haveRoot ⟨t,r.2.1⟩)
    exact .inl (Z.1.eq_of_same_members a b fun z => ⟨fun h => (ax z h).elim,fun h => (by' z h).elim⟩)

/-- Equality is forced by the two actual native cone-inclusion reads,
even when both source candidate cones have infinite branches. -/
theorem native_ms_cone_eq {w D B A x y i : N.Domain}
    {P Q T Pool L e θ C J' Λ f g a b : M.Domain}
    (hw : M.IsOmega (u.map w)) (ord : M.IsOrdinal Λ)
    (number : M.IsSetInjectionFromTo I e L (u.map w))
    (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J')
    (fx : MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map x) f)
    (gy : MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map y) g)
    (ia : Rd_entry_d (u.map i) a f) (ib : Rd_entry_d (u.map i) b g)
    (ma : MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map x) (u.map i) a)
    (mb : MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map y) (u.map i) b)
    (cand : ∀ j : N.Domain, N.mem j w → ∀ t, Rd_entry_d t (u.map j) e →
      (NativeCandidate D B x j ↔ Rq_candidate_d (u.map w) P Q T (u.map x) t) ∧
      (NativeCandidate D B y j ↔ Rq_candidate_d (u.map w) P Q T (u.map y) t))
    (pref : ∀ j : N.Domain, ∀ t v, Rd_entry_d t (u.map i) e → Rd_entry_d v (u.map j) e →
      (Rd_entry_d i j A ↔ M.MemberSubset t v))
    (xy : NativeConeLe w D B A i x y) (yx : NativeConeLe w D B A i y x) :
    a=b := by
  have ab := native_ms_cone_le Z u hw ord number charts fx gy ia ib ma mb cand pref xy
  have ba := native_ms_cone_le Z u hw ord number charts gy fx ib ia mb ma
    (fun j jw t tj => (cand j jw t tj).symm) pref yx
  exact ab.elim id (fun lt => ba.elim Eq.symm (fun gt =>
    (KP.mem_irrefl_d K b ((ord.mem (gy.1.bound_l ib).2).transitive a lt b gt)).elim))

/-- The actual tables are constructed, not assumed to exist. They
give one fixed native sufficient order read on every coordinate
and every pair of original names. -/
theorem actual_ms_native_dominance_table {w R : N.Domain}
    (real : Baire_d J w R) (upper : Baire_d I (u.map w) (u.map R))
    {P Q T Pool L e θ C J' Λ : M.Domain}
    (words : Fseq_space_d I (u.map w) Pool L)
    (number : M.IsSetInjectionFromTo I e L (u.map w))
    (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J')
    (ord : M.IsOrdinal Λ) :
    ∃ D B A : N.Domain, Fseq_space_d J w w D ∧
      ∀ x y i : N.Domain, N.mem x R → N.mem y R →
        ∀ f g a b,
          MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map x) f →
          MSSolution (u.map w) P Q T Pool e θ J' Λ (u.map y) g →
          Rd_entry_d (u.map i) a f → Rd_entry_d (u.map i) b g →
          MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map x) (u.map i) a →
          MSMinimumAt (u.map w) P Q T Pool e θ J' Λ (u.map y) (u.map i) b →
          (NativeConeLe w D B A i x y → a=b ∨ M.mem a b) ∧
          (NativeConeLe w D B A i x y → NativeConeLe w D B A i y x → a=b) := by
  obtain ⟨D,B,ds,cand⟩ := actual_ms_candidate_table_original W Z u real upper words number
  obtain ⟨A,pref⟩ := actual_ms_candidate_prefix_original W Z u real upper number
  refine ⟨D,B,A,ds,fun x y i xr yr f g a b fx gy ia ib ma mb => ⟨?_,?_⟩⟩
  · exact native_ms_cone_le Z u upper.1 ord number charts fx gy ia ib ma mb
      (fun j jw t tj => ⟨cand j x jw xr t tj,cand j y jw yr t tj⟩)
      (pref i)
  · exact native_ms_cone_eq Z u upper.1 ord number charts fx gy ia ib ma mb
      (fun j jw t tj => ⟨cand j x jw xr t tj,cand j y jw yr t tj⟩)
      (pref i)

#print axioms actual_ms_native_dominance_table
#print axioms native_ms_cone_eq
#print axioms ms_inactive_minimum_zero
#print axioms native_ms_cone_le
end UltimateL.Woodin44.MSCandidate
