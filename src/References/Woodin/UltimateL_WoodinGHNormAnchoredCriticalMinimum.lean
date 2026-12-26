import UltimateL_WoodinGHNormAnchoredPassingMinimum
import UltimateL_WoodinGHNormCriticalRealTear

/-! The actual least high passing predecessor containing the same actual successful set has an explicit new
real set. All new real sets at this predecessor are genuine defects
of the decoder's first missing-rank row at the ambient V_(omega+1). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 1000000

theorem gh_norm_anchored_critical_minimum {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T C q L D,
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧ GhNormHighIndex (M:=M) γ ∧ M.mem E V ∧
      GhNormPassingMicro Z b.w R S γ V W i T C q L r E ∧
      (∀ a,M.mem a γ → GhNormHighIndex (M:=M) a → ∀ V' W' T' C' q' L',M.mem E V' →
        ¬GhNormPassingMicro Z b.w R S a V' W' i T' C' q' L' r E) ∧
      M.mem D W ∧ M.MemberSubset D R ∧ ¬M.mem D V ∧ ¬M.mem D T ∧
      ∀D',M.mem D' W → M.MemberSubset D' R → ¬M.mem D' V →
      ∃ a X B₀ F J₀ s Y, M.mem X T ∧ M.mem B₀ T ∧ M.mem F T ∧ (∀u,M.mem u T → Vc_d a X B₀ F u) ∧
        GhRelativeAssignments Z T b.w X J₀ ∧ M.mem L X ∧ M.SuccessorOf s b.w ∧
        V_d J s Y ∧ GhNormRankTear Z T W a F s Y D' := by
  obtain ⟨r,E,γ,V,δ,W,i,T,C,q,L,D,rr,er,goal,least,succ,less,stage,high,ground,m,min,bw,br,bv,bt⟩ :=
    gh_norm_anchored_passing_minimum Z bs dc idx xr sel
  have ss := sel.genuine.seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := sel.genuine.seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er goal
  exact ⟨r,E,γ,V,δ,W,i,T,C,q,L,D,rr,er,goal,least,succ,less,stage,high,ground,m,min,bw,br,bv,bt,
    fun D' dw dr dv=>m.critical_real_tear Z bs.reals ss rs high ⟨z,er z ze,ze⟩ dw dr dv⟩

#print axioms gh_norm_anchored_critical_minimum
end UltimateL.Intro.RankMarker
