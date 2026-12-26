import YesMetaZFC.SetTheory.CumulativeRelativeAlgebra
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Rank

/-! A native rank witness in a merely transitive carrier is correct
for membership of every *carrier object*. No Power Set axiom of the
carrier and no false equality to the whole external rank stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

private set_predicate NativeRankLower / nativeRankLower_m (T a F b) in M using Z.1,J :=
  ⟪b ∈ a → ∀ H V, rd_entry0_sat_l(b,H,F) → v_sat_l(b,V) → ∀ x ∈ T, x ∈ V → x ∈ H⟫

theorem gh_norm_native_rank_cut {T a X V : M.Domain} (tr : M.TransitiveSet T) (xt : M.mem X T)
    (localRank : Vr_d T a X) (outer : V_d J a V) :
    ∀ x, M.mem x T → (M.mem x X ↔ M.mem x V) := by
  have up := localRank.subset_l Z tr xt outer
  obtain ⟨B,F,bt,_,cert⟩ := localRank
  have fn := (cert X xt).2.1
  have oa := v_ordinal_l J outer
  let φ : UnarySchema 3 := ⟨closedₛ nativeRankLower_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [T,a,F].get i,fun _=>a⟩
  have sat i : φ.denote ρ i ↔ M.mem i a → ∀ H V, Rd_entry_d i H F → V_d J i V →
      ∀ x, M.mem x T → M.mem x V → M.mem x H := by
    simp only [φ,schema_eval,nativeRankLower_sat_l Z];rfl
  have step {b H W} (rank : V_d J b W) (sub : M.MemberSubset b a)
      (eqn : ∀ t, M.mem t T → Vc_step_d b B F H t)
      (ih : ∀ c, M.mem c b → ∀ P L, Rd_entry_d c P F → V_d J c L →
        ∀ t, M.mem t T → M.mem t L → M.mem t P) :
      ∀ t, M.mem t T → M.mem t W → M.mem t H := by
    intro t tt tw
    obtain ⟨c,L,cb,low,inL⟩ := (ZF.v_unfold_l J Z rank t).mp tw
    obtain ⟨P,pB,edge⟩ := fn.2.1 c (sub c cb)
    exact (eqn t tt).mpr ⟨c,cb,P,pB,edge,fun v vt => ih c cb P L edge low v (tr t tt v vt) (inL v vt)⟩
  have all b : φ.denote ρ b := ZF.mem_ind_l M Z J φ ρ (fun b ih => (sat b).mpr (fun ba H W edge lo =>
    have hB := (fn.bound_l edge).2
    step lo (oa.transitive.memberSubset ba) (fun t tt => (cert t tt).2.2.1 b ba H hB edge)
      (fun c cb => (sat c).mp (ih c cb) (oa.transitive b ba c cb)))) b
  have down := step outer (fun _ h=>h) (fun t tt => (cert t tt).2.2.2) (fun c ca => (sat c).mp (all c) ca)
  exact fun x xt' => ⟨up x,down x xt'⟩

#print axioms gh_norm_native_rank_cut
end UltimateL.Intro.RankMarker
