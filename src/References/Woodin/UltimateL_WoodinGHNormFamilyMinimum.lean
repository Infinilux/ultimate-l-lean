import UltimateL_WoodinGHSlidingMinimum
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinGHVoteLowRetract

/-! A genuine set of packed candidate rows supports internal signed
Wadge minimization. A minimum among the rows is a minimum for the original
test only under the explicit coinitiality property; constructing the
canonical Δ²₁ family is a separate statement. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNormFamilyRow / ghNormFamilyRow_m (w R f g D r E) in M :=
  ⟪E ⊆ R ∧ ∀ t ∈ R, t ∈ E ↔ ∃ c ∈ D, GhCodePair(w,f,g,r,t,c)⟫

include Z in
/-- This exact row survives as an actual member set; no representative
real is selected for the entire family. -/
theorem gh_norm_family_row_exists_unique (w R f g D r : M.Domain) :
    ∃ E, GhNormFamilyRow (M:=M) w R f g D r E ∧
      ∀ F, GhNormFamilyRow (M:=M) w R f g D r F → F = E := by
  obtainₛ E,read := ⟪t ∈ R | ∃ c ∈ D, GhCodePair(w,f,g,r,t,c)⟫
  have row : GhNormFamilyRow (M:=M) w R f g D r E :=
    ⟨fun t te => ((read t).mp te).1,
      fun t tr => (read t).trans (and_iff_right tr)⟩
  refine ⟨E,row,fun F h => Z.1.eq_of_same_members F E fun t => ?_⟩
  by_cases tr : M.mem t R
  · exact (h.2 t tr).trans (row.2 t tr).symm
  · exact iff_of_false (fun ft => tr (h.1 t ft)) (fun et => tr (row.1 t et))

def GhNormFamilyCoinitial (w R I x f g D : M.Domain) : Prop :=
  ∀ E, M.MemberSubset E R → GhFixedGoal (M:=M) x f g E R →
    ∃ r F, M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g D r F ∧
      GhFixedGoal (M:=M) x f g F R ∧ GhSignedReducible Z R I F E

def GhNormKeep (w R I x f g D r E : M.Domain) : Prop :=
  M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g D r E ∧
    GhFixedGoal (M:=M) x f g E R ∧
    ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B

set_option maxHeartbeats 1100000 in
include Z in
theorem gh_norm_family_candidates (w R f g x D : M.Domain) :
    ∃ C, ∀ E, M.mem E C ↔ GhFixedGoal (M:=M) x f g E R ∧
      ∃ r, M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g D r E := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  let q := ghTraceReal decode decode_closed
  let t : Fin 3 → Term 5 := fun i => .bound i.succ.succ
  let φ : UnarySchema 4 := ⟨closedₛ[rt_lower_closed_l q .newest (.bound 1) t rfl rfl
    (fun _ => rfl)] rt_lower_m q .newest (.bound 1) t⟩
  let ρ : Env M 4 := ⟨Fin.cases R (fun i => [x,f,g].get i),fun _ => R⟩
  obtain ⟨T,law⟩ := ZF.separates_l Z φ ρ P
  have eq H : M.mem H T ↔ M.MemberSubset H R ∧ GhFixedGoal (M:=M) x f g H R := by
    refine (law H).trans (and_congr (pow H) ?_)
    simp only [φ,schema_eval,rt_lower_sat_l Z.1]
    exact Iff.of_eq (congrArg (Rt_truth_d H R q) (funext fun _ => rfl))
  obtainₛ C,read := ⟪E ∈ T | ∃ r ∈ R, GhNormFamilyRow(w,R,f,g,D,r,E)⟫
  refine ⟨C,fun E => (read E).trans ⟨?_,?_⟩⟩
  · rintro ⟨et,r,rr,er⟩
    exact ⟨((eq E).mp et).2,r,rr,er⟩
  · rintro ⟨hit,r,rr,er⟩
    exact ⟨(eq E).mpr ⟨er.1,hit⟩,r,rr,er⟩

include Z in
theorem gh_norm_family_row_minimum {w R I x f g D : M.Domain}
    (mn : GhDegreeMinimum Z R I)
    (start : ∃ r E, M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g D r E ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ r E, M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g D r E ∧ GhFixedGoal (M:=M) x f g E R ∧
      ∀ s B, M.mem s R → GhNormFamilyRow (M:=M) w R f g D s B →
        GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B := by
  obtain ⟨C,read⟩ := gh_norm_family_candidates Z w R f g x D
  obtain ⟨r,F,rr,row,hit⟩ := start
  obtain ⟨E,ec,least⟩ := mn C (fun B bc => by
    obtain ⟨_,s,_,bs⟩ := (read B).mp bc
    exact bs.1) ⟨F,(read F).mpr ⟨hit,r,rr,row⟩⟩
  obtain ⟨yes,s,sr,es⟩ := (read E).mp ec
  exact ⟨s,E,sr,es,yes,fun t B tr bt hb => least B ((read B).mpr ⟨hb,t,tr,bt⟩)⟩

include Z in
theorem gh_norm_family_coinitial_of_keep {w R I x f g D r E : M.Domain}
    (keep : GhNormKeep Z w R I x f g D r E) : GhNormFamilyCoinitial Z w R I x f g D := by
  intro B br hb
  exact ⟨r,E,keep.1,keep.2.1,keep.2.2.1,keep.2.2.2 B br hb⟩

include Z in
theorem gh_norm_family_keep_exists {w R I x f g D : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) :
    ∃ r E, GhNormKeep Z w R I x f g D r E := by
  obtain ⟨B,br,bh⟩ := start
  obtain ⟨r,B',rr,b',bh',_⟩ := cover B br bh
  obtain ⟨s,E,sr,row,hit,least⟩ :=
    gh_norm_family_row_minimum Z mn ⟨r,B',rr,b',bh'⟩
  refine ⟨s,E,sr,row,hit,?_⟩
  intro C cr hc
  obtain ⟨t,F,tr,fr,hf,fc⟩ := cover C cr hc
  exact (gh_signed_iff_either_reduces Z real finite row.1).mpr
    (either_reduces_trans Z real
      ((gh_signed_iff_either_reduces Z real finite row.1).mp (least t F tr fr hf))
      ((gh_signed_iff_either_reduces Z real finite fr.1).mp fc))

include Z in
theorem gh_norm_family_minimum {w R I x f g D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) :
    ∃ r E A S U β ζ, GhNormKeep Z w R I x f g D r E ∧ GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  obtain ⟨r,E,keep⟩ := gh_norm_family_keep_exists Z real finite mn start cover
  obtain ⟨A,S,U,β,ζ,cut⟩ := gh_sliding_minimum Z real ad dc idx finite xr mn
    keep.2.1.1 keep.2.2.1 keep.2.2.2
  exact ⟨r,E,A,S,U,β,ζ,keep,cut⟩

include Z in
/-- An actual family can always be built after choosing a global
minimum. This explicit construction does *not* give a real-parameter
canonical or Δ²₁ family. -/
theorem gh_norm_family_uncanonical_exists {w R I x f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ D r E A S U β ζ, GhNormKeep Z w R I x f g D r E ∧ GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  obtain ⟨E,A,S,U,β,ζ,cut⟩ := gh_sliding_start Z real ad dc idx finite xr mn start
  have rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtainₛ D,read := ⟪c ∈ R | ∃ t ∈ E, GhCodePair(w,f,g,x,t,c)⟫
  have row : GhNormFamilyRow (M:=M) w R f g D x E := by
    refine ⟨cut.1,?_⟩
    intro t tr
    constructor
    · intro te
      obtain ⟨c,ct⟩ := gh_codePair_exists Z real.1 idx (rf x xr) (rf t tr)
      exact ⟨c,(read c).mpr ⟨(real.2 c).mpr (fn0_function_l K ct.1),t,te,ct⟩,ct⟩
    · rintro ⟨c,cd,tc⟩
      obtain ⟨_,s,se,sc⟩ := (read c).mp cd
      have h := (gh_pair_prefix_components Z idx (rf x xr) (rf t tr)
        (rf x xr) (rf s (cut.1 s se)) (fun _ m => m) tc sc (fun _ _ _ m => m)).2
      have eq : t = s := (rf t tr).ext_l Z.1 (rf s (cut.1 s se)) (fun i iw => by
        obtain ⟨d,_,id⟩ := (rf t tr).2.1 i iw
        exact ⟨d,id,h i iw d id⟩)
      exact eq.symm ▸ se
  exact ⟨D,x,E,A,S,U,β,ζ,⟨xr,row,cut.2.1,cut.2.2.1⟩,cut⟩

#print axioms gh_norm_family_row_exists_unique
#print axioms gh_norm_family_row_minimum
#print axioms gh_norm_family_minimum
#print axioms gh_norm_family_uncanonical_exists
end UltimateL.Intro.RankMarker
