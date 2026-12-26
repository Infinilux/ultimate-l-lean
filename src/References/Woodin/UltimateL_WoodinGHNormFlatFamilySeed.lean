import UltimateL_WoodinGHNormIntrinsicChartTest
import UltimateL_WoodinGHSeedTest
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNormObjEq / ghNormObjEq_m (x y) in M := ⟪(∀ a ∈ x, a ∈ y) ∧ ∀ z ∈ y, z ∈ x⟫

theorem gh_norm_obj_eq_delta {n} (a b : Term n) : (ghNormObjEq_m a b).IsDelta0 :=
  .conj (.forallMem _ (.mem _ _)) (.forallMem _ (.mem _ _))

include Z in
theorem gh_norm_obj_eq {x y : M.Domain} : GhNormObjEq (M:=M) x y ↔ x=y :=
  ⟨fun h => Z.1.eq_of_same_members _ _ fun u=>⟨h.1 u,h.2 u⟩,
    fun h => h ▸ ⟨fun _ => id,fun _ => id⟩⟩

set_predicate GhNormRealReach4 / ghNormRealReach4_m (x R) in M :=
  ⟪GhNormObjEq(x,R) ∨ ∃ r ∈ R, GhNormObjEq(x,r) ∨ ∃ p ∈ r, GhNormObjEq(x,p) ∨
    ∃ a ∈ p, GhNormObjEq(x,a) ∨ ∃ b ∈ a, GhNormObjEq(x,b)⟫

theorem gh_norm_reach4_delta {n} (a b : Term n) : (ghNormRealReach4_m a b).IsDelta0 :=
  .disj (gh_norm_obj_eq_delta ..) (.existsMem _ (.disj (gh_norm_obj_eq_delta ..) (.existsMem _
    (.disj (gh_norm_obj_eq_delta ..) (.existsMem _ (.disj (gh_norm_obj_eq_delta ..)
      (.existsMem _ (gh_norm_obj_eq_delta ..))))))))

include Z in
private theorem reach4_iff {x R : M.Domain} :
    GhNormRealReach4 (M:=M) x R ↔ tc_real_reach_d M 4 x R := by
  simp only [GhNormRealReach4,gh_norm_obj_eq Z,tc_real_reach_d]

/-- A genuinely bounded test identifying the full seed of a family
P of subsets of the Baire space, not just the seed of one subset.
No transitive closure computed only inside the chart is used. -/
set_predicate GhNormFlatSeed / ghNormFlatSeed_m (R P S) in M :=
  ⟪(∀ x ∈ S, ∀ y ∈ x, y ∈ S) ∧ ∃ p ∈ S, P ∈ p ∧ R ∈ p ∧
    (∀ z ∈ p, GhNormObjEq(z,P) ∨ GhNormObjEq(z,R)) ∧
    ∀ x ∈ S, GhNormObjEq(x,p) ∨ GhNormObjEq(x,P) ∨ x ∈ P ∨ GhNormRealReach4(x,R)⟫

theorem gh_norm_flat_seed_delta {n} (r p s : Term n) : (ghNormFlatSeed_m r p s).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..))) (.existsMem _ (.conj (.mem ..) (.conj (.mem ..)
    (.conj (.forallMem _ (.disj (gh_norm_obj_eq_delta ..) (gh_norm_obj_eq_delta ..)))
      (.forallMem _ (.disj (gh_norm_obj_eq_delta ..) (.disj (gh_norm_obj_eq_delta ..)
        (.disj (.mem ..) (gh_norm_reach4_delta ..)))))))))

include Z in
theorem gh_norm_flat_seed_exact {w R P S : M.Domain} (real : Baire_d J w R)
    (family : ∀ A, M.mem A P → M.MemberSubset A R) :
    GhNormFlatSeed (M:=M) R P S ↔ Seed (M:=M) P R S := by
  constructor
  · rintro ⟨tr,p,ps,pr,rr,pair,covers⟩
    have pp : Pair_d M p P R := by
      intro z
      exact ⟨fun zp => ((or_congr (gh_norm_obj_eq Z) (gh_norm_obj_eq Z)).mp (pair z zp)),
        fun h => h.elim (fun e=>e ▸ pr) (fun e=>e ▸ rr)⟩
    refine ⟨p,pp,tr,ps,?_⟩
    intro V tv pv x xs
    have pV := tv _ pv _ pr
    have rV := tv _ pv _ rr
    rcases covers x xs with a|a|xp|h
    · exact (gh_norm_obj_eq Z).mp a ▸ pv
    · exact (gh_norm_obj_eq Z).mp a ▸ pV
    · exact tv _ pV _ xp
    · exact tc_real_reach_mem_l tv rV 4 ((reach4_iff Z).mp h)
  · rintro ⟨p,pp,tc⟩
    have pP := (pp P).mpr (.inl rfl)
    have pR := (pp R).mpr (.inr rfl)
    obtain ⟨C,tcR⟩ := ZF.tc_exists_l J Z R
    obtainₛ U,lU := ⟪C ∪ P⟫
    obtainₛ V,lV := ⟪U ∪ {P}⟫
    obtainₛ W,lW := ⟪V ∪ {p}⟫
    have has x : M.mem x W ↔ ((M.mem x C ∨ M.mem x P) ∨ x=P) ∨ x=p :=
      (lW x).trans (or_congr ((lV x).trans (or_congr (lU x) Iff.rfl)) Iff.rfl)
    have trans : M.TransitiveSet W := by
      intro a aw u ua
      apply (has u).mpr
      rcases (has a).mp aw with ((ac|ap)|rfl)|rfl
      · exact .inl (.inl (.inl (tcR.1 a ac u ua)))
      · exact .inl (.inl (.inl (tcR.1 R tcR.2.1 u (family a ap u ua))))
      · exact .inl (.inl (.inr ua))
      · rcases (pp u).mp ua with rfl|rfl
        · exact .inl (.inr rfl)
        · exact .inl (.inl (.inl tcR.2.1))
    refine ⟨tc.1,p,tc.2.1,pP,pR,fun z zp =>
      (or_congr (gh_norm_obj_eq Z) (gh_norm_obj_eq Z)).mpr ((pp z).mp zp),?_⟩
    intro x xs
    rcases (has x).mp (tc.2.2 W trans ((has p).mpr (.inr rfl)) x xs) with ((xc|xp)|ep)|et
    · exact .inr (.inr (.inr ((reach4_iff Z).mpr ((tc_real_reach_l Z real.1
        (fun u ur=>fn0_of_function_l K ((real.2 u).mp ur)) tcR x).mp xc))))
    · exact .inr (.inr (.inl xp))
    · exact .inr (.inl ((gh_norm_obj_eq Z).mpr ep))
    · exact .inl ((gh_norm_obj_eq Z).mpr et)

#print axioms gh_norm_flat_seed_exact
end UltimateL.Intro.RankMarker