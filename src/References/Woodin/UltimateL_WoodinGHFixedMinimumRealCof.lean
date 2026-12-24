import UltimateL_WoodinGHLocalFixedHighCof
import UltimateL_WoodinGHFixedFirstGap
import UltimateL_WoodinGHOriginalBoundary
import UltimateL_WoodinGHTraceMinimum

/-! A nonempty original fixed test yields an actual signed minimum,
its actual marked decoder, the first root of its actual seed, and
internal cofinality omega of that very height already in L(R). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal FilterZF Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The signed minimum, marked graph and decoder height are from the
same E; the copy of the cofinality witness is in the pure-real inner
model and contains that exact height. -/
def GhFixedMinimumInReals (w R x f g I : M.Domain) : Prop :=
  ∃ E A S X β P F, M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R ∧
    (∀ B, M.MemberSubset B R → GhFixedGoal (M := M) x f g B R → GhSignedReducible Z R I E B) ∧
    M.MemberSubset A R ∧ Seed (M := M) A R S ∧ Ja_d S β X ∧ GhFirstRootAt (M := M) S x β ∧
    Wc_map_d R P X F ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    GhLiteralAnchors w R f g F ∧
    ∀ T (t : Seed (M := M) R R T),
      let L := relativeModel Z T
      let K := la_model_zf_l T Z t.transitive
      ∃ v b : L.Domain, v.val = w ∧ b.val = β ∧ L.IsOmega v ∧
        L.IsCofinality (kp_pair_l (ZF.modelsKP K)) v b

include Z in
set_option maxHeartbeats 1500000 in
theorem gh_fixed_minimum_real_cof {w R x f g I : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (nativeWords : Fseq_space_d J w w I) (xr : M.mem x R)
    (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R) :
    GhFixedMinimumInReals Z w R x f g I := by
  obtain ⟨E,er,yes,least⟩ := gh_least_real_solution Z (ghTraceReal decode decode_closed)
    (fun i => [x,f,g].get i) mn start
  obtain ⟨P,X,F,A,S,wf,read,edge,literal,ar,seed,⟨sX,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp yes
  obtain ⟨β,_,up,_,_⟩ := gh_ready_limit Z wf.transitive sX ready
  have first := gh_fixed_min_native_first_root Z real dc idx nativeWords xr er least seed ar up sX ready root
    wf read edge literal
  exact ⟨E,A,S,X,β,P,F,er,yes,least,ar,seed,up,first,wf,read,edge,literal,
    fun _ t => gh_first_root_seed_cof_omega Z real dc ar seed first (fun _ => id) t⟩

/-- The signed minimum and DC in the actual one-generator model of
the trace countermodel are the existing theorems, not added inputs. -/
theorem gh_fixed_minimum_real_cof_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (trace : V.SatisfiesSentence traceSentence) {ω U B S : V.Domain}
    (full : Baire_d (pairs C) ω U) (sub : V.MemberSubset B U)
    (ub : UniversalBaire (M := V) ω U B) (seed : Seed (M := V) B U S) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S
    let Z := la_model_zf_l S D seed.transitive
    let R := seed.real D
    ∀ {w x f g I : N.Domain},
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g →
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w I → N.mem x R →
      (∃ E, N.MemberSubset E R ∧ GhFixedGoal (M := N) x f g E R) → GhFixedMinimumInReals Z w R x f g I := by
  intro D N Z R w x f g I real idx words xr start
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C count pc trace full sub ub seed w I real words
  exact gh_fixed_minimum_real_cof Z real dc idx words xr mn start

#print axioms gh_fixed_minimum_real_cof
#print axioms gh_fixed_minimum_real_cof_of_trace
end UltimateL.Intro.RankMarker
