import UltimateL_WoodinGHPackedRankCutUnion
import UltimateL_WoodinGHDiagonalBound

/-! The first actual obstruction to the positive-tree route cannot be a
limit of internal cofinality omega. Neither an internal sequence of
tree witnesses nor a positive tree for the global comparison is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g F η B ζ T : M.Domain}

set_predicate GhTrueCutPositive / ghTrueCutPositive_m (w R f g F η) in M using Z, J, Z.1 :=
  ⟪∃ B, (∀ c, c ∈ B ↔ c ∈ R ∧ GhActualPackedCut(w,R,f,g,F,η,c)) ∧
    ∃ p, Formula.satisfies_isOrdinal_iff(p) ∧ GhTreeOn(w,R,B,p)⟫

include Z in
theorem gh_true_cut_positive_iff (real : Baire_d J w R)
    (cut : ∀ c, M.mem c B ↔ M.mem c R ∧ GhActualPackedCut (M:=M) w R f g F η c) :
    GhTrueCutPositive Z w R f g F η ↔ ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B := by
  constructor
  · rintro ⟨B',bc,p,op,Q,S,T,pq,ss,tr,read⟩
    obtain rfl := Z.1.eq_of_same_members B' B (fun c => (bc c).trans (cut c).symm)
    exact ⟨p,op,Q,S,T,pq,ss,tr,fun x xf => read x ((real.2 x).mpr (fn0_function_l K xf))⟩
  · rintro ⟨p,op,Q,S,T,pq,ss,tr,read⟩
    exact ⟨B,cut,p,op,Q,S,T,pq,ss,tr,fun x xr => read x (fn0_of_function_l K ((real.2 x).mp xr))⟩

/-- Closure of positive genuine cuts at internal omega-cofinal limits,
including those whose underlying ordinal is *uncountable*. -/
theorem gh_true_cut_positive_cfomega (real : Baire_d J w R) (th : Theta J R θ)
    (dc : Dc_d J w) (oη : M.IsOrdinal η) (cfω : M.IsCofinality J w η)
    (below : ∀ ξ, M.mem ξ η → GhTrueCutPositive Z w R f g F ξ) :
    GhTrueCutPositive Z w R f g F η := by
  obtain ⟨C,co⟩ := cfω.2.1
  obtain ⟨cf,cofinal⟩ := UltimateL.RouteA.cofinal_function Z co
  obtain ⟨B,exactCut⟩ := gh_actual_packed_cut_exists Z w R f g F η
  obtainₛ L,un := ⟪w ∪ R⟫
  obtainₛ W,_rel,rd := ⟪n,c ∈ L | n ∈ w ∧ c ∈ R ∧ ∃ ξ,
    rd_entry0_sat_l(n,ξ,C) ∧ GhActualPackedCut(w,R,f,g,F,ξ,c)⟫ using J
  have row n ξ (nw : M.mem n w) (nξ : Rd_entry_d n ξ C) c (cr : M.mem c R) :
      Rd_entry_d n c W ↔ GhActualPackedCut (M:=M) w R f g F ξ c := by
    constructor
    · intro nc
      obtain ⟨_,_,_,_,ξ',nξ',h⟩ := (rd n c).mp nc
      exact cf.1.2 n ξ ξ' nξ nξ' ▸ h
    · intro h
      exact (rd n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),nw,cr,ξ,nξ,h⟩
  apply (gh_true_cut_positive_iff Z real exactCut).mpr
  apply gh_positive_omega_union Z real th dc (W:=W)
  · intro n nw B' cell
    obtain ⟨ξ,ξη,nξ⟩ := cf.2.2 n nw
    exact (gh_true_cut_positive_iff Z real
      (fun c => (cell c).trans (and_congr_right fun cr => row n ξ nw nξ c cr))).mp (below ξ ξη)
  intro c
  rw [exactCut c]
  apply and_congr_right
  intro cr
  constructor
  · rintro ⟨u,ur,v,vr,uv,b,bη,vb,a,ab,ua⟩
    obtain ⟨n,ξ,nw,nξ,bξ⟩ := cofinal b bη
    exact ⟨n,nw,(row n ξ nw nξ c cr).mpr ⟨u,ur,v,vr,uv,b,bξ,vb,a,ab,ua⟩⟩
  · rintro ⟨n,nw,nc⟩
    obtain ⟨ξ,ξη,nξ⟩ := cf.2.2 n nw
    obtain ⟨u,ur,v,vr,uv,b,bξ,vb,a,ab,ua⟩ := (row n ξ nw nξ c cr).mp nc
    exact ⟨u,ur,v,vr,uv,b,oη.transitive ξ ξη b bξ,vb,a,ab,ua⟩

/-- At a countably-cofinal full length, if no positive tree projects to
the original rank comparison, there is an actual *least* proper cut that
fails; that ordinal itself does not have countable cofinality. -/
theorem gh_first_failed_true_cut (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (th : Theta J R θ) (dc : Dc_d J w) (oz : M.IsOrdinal ζ)
    (rank : M.IsSetFunctionFromTo J F R ζ) (tr : M.MemberSubset T R)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair w f g u v c →
      (M.mem c T ↔ GhRankLt (M:=M) ζ F u v))
    (cof : M.IsCofinality J w ζ)
    (bad : ¬∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p T) :
    ∃ τ, M.mem τ ζ ∧ (¬ GhTrueCutPositive Z w R f g F τ) ∧
      (∀ ξ, M.mem ξ τ → GhTrueCutPositive Z w R f g F ξ) ∧ ¬ M.IsCofinality J w τ := by
  classical
  have fails : ∃ ξ, M.mem ξ ζ ∧ ¬ GhTrueCutPositive Z w R f g F ξ := by
    apply Classical.byContradiction
    intro none
    apply bad
    apply gh_packed_rank_positive_of_true_cuts Z real idx th dc rank tr code cof
    intro ξ B ξζ cut
    exact (gh_true_cut_positive_iff Z real cut).mp (Classical.byContradiction (fun h => none ⟨ξ,ξζ,h⟩))
  obtainₛ D,rd := ⟪ξ ∈ ζ | ¬ GhTrueCutPositive(w,R,f,g,F,ξ)⟫
  obtain ⟨b,bζ,fail⟩ := fails
  obtain ⟨τ,τD,least⟩ := KP.mem_minimal_exists_d K ⟨b,(rd b).mpr ⟨bζ,fail⟩⟩
  obtain ⟨τζ,badτ⟩ := (rd τ).mp τD
  have good ξ (ξτ : M.mem ξ τ) : GhTrueCutPositive Z w R f g F ξ :=
    Classical.byContradiction (fun h => least ξ ((rd ξ).mpr ⟨oz.transitive τ τζ ξ ξτ,h⟩) ξτ)
  exact ⟨τ,τζ,badτ,good,fun cf => badτ (gh_true_cut_positive_cfomega Z real th dc (oz.mem τζ) cf good)⟩

#print axioms gh_true_cut_positive_iff
#print axioms gh_true_cut_positive_cfomega
#print axioms gh_first_failed_true_cut
end UltimateL.Intro.RankMarker