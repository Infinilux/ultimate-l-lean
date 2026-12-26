import UltimateL_WoodinGHPositiveOmegaUnion
import UltimateL_WoodinGHPresentedAdjunction
import UltimateL_WoodinGHPointInstructions
import RouteAUltimate

/-! Actual cofinal cuts of the same rank comparison, on all of Baire space.
The internal rank graph builds the incidence sets; the proof does not add
that graph as a parameter to any definition promised by the fixed test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g A ζ T θ : M.Domain}

set_predicate GhActualPackedCut / ghActualPackedCut_m (w R f g A η c) in M :=
  ⟪∃ u ∈ R, ∃ v ∈ R, GhCodePair(w,f,g,u,v,c) ∧
    ∃ b ∈ η, rd_entry0_sat_l(v,b,A) ∧ ∃ a ∈ b, rd_entry0_sat_l(u,a,A)⟫

include Z in
/-- The literal cut set exists at every actual ordinal, without claiming
any tree or absoluteness of the definition to a smaller generating model. -/
theorem gh_actual_packed_cut_exists (w R f g A η : M.Domain) :
    ∃ B, ∀ c, M.mem c B ↔ M.mem c R ∧ GhActualPackedCut (M:=M) w R f g A η c := by
  obtainₛ B,rb := ⟪c ∈ R | GhActualPackedCut(w,R,f,g,A,η,c)⟫
  exact ⟨B,rb⟩

/-- Truncation can be read from two comparisons in the **same** original
packed T using any real t of rank η. No choice of a row of certificates
or agreement of competing rank assignments is involved. -/
theorem gh_packed_cut_at_representative
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (rank : M.IsSetFunctionFromTo J A R ζ)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair w f g u v c →
      (M.mem c T ↔ GhRankLt (M:=M) ζ A u v))
    {η u v t c d : M.Domain} (tr : M.mem t R) (tη : Rd_entry_d t η A)
    (ur : M.mem u R) (vr : M.mem v R) (uv : GhCodePair w f g u v c)
    (vt : GhCodePair w f g v t d) :
    GhActualPackedCut (M:=M) w R f g A η c ↔ M.mem c T ∧ M.mem d T := by
  have rf u (uR : M.mem u R) := fn0_of_function_l K ((real.2 u).mp uR)
  rw [code u v c ur vr uv,code v t d vr tr vt]
  constructor
  · rintro ⟨u',uR,v',vR,uv',b,bη,vb,a,ab,ua⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf u ur) (rf v vr) (rf u' uR) (rf v' vR) uv uv'
    exact ⟨⟨a,rank.output_mem_of_pairMember ua,ua,b,rank.output_mem_of_pairMember vb,vb,ab⟩,
      b,rank.output_mem_of_pairMember vb,vb,η,rank.output_mem_of_pairMember tη,tη,bη⟩
  rintro ⟨⟨a,_,ua,b,_,vb,ab⟩,b',_,vb',η',_,tη',bη'⟩
  obtain rfl := rank.1.2 v b b' vb vb'
  obtain rfl := rank.1.2 t η η' tη tη'
  exact ⟨u,ur,v,vr,uv,b,bη',vb,a,ab,ua⟩

/-- A cofinal sequence of genuinely positive true cuts suffices. In
particular the cut ordinals themselves need not be countable, and no
complement tree, reflection, or choice of a sequence outside M is used. -/
theorem gh_packed_rank_positive_of_cofinal_cuts
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (th : Theta J R θ) (dc : Dc_d J w)
    (rank : M.IsSetFunctionFromTo J A R ζ) (tr : M.MemberSubset T R)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair w f g u v c →
      (M.mem c T ↔ GhRankLt (M:=M) ζ A u v))
    {C : M.Domain} (co : M.IsCofinalOrdinalSequence J C w ζ)
    (parts : ∀ n η B, M.mem n w → Rd_entry_d n η C →
      (∀ c, M.mem c B ↔ M.mem c R ∧ GhActualPackedCut (M:=M) w R f g A η c) →
      ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B) :
    ∃ κ, M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ T := by
  obtain ⟨cf,strict⟩ := UltimateL.RouteA.cofinal_function Z co
  obtainₛ L,un := ⟪w ∪ R⟫
  obtainₛ W,_rel,entry := ⟪n,c ∈ L | n ∈ w ∧ c ∈ R ∧ ∃ η,
    rd_entry0_sat_l(n,η,C) ∧ GhActualPackedCut(w,R,f,g,A,η,c)⟫ using J
  have row n η (nw : M.mem n w) (nη : Rd_entry_d n η C) c (cr : M.mem c R) :
      Rd_entry_d n c W ↔ GhActualPackedCut (M:=M) w R f g A η c := by
    constructor
    · intro nc
      obtain ⟨_,_,_,_,η',nη',h⟩ := (entry n c).mp nc
      exact cf.1.2 n η η' nη nη' ▸ h
    · intro h
      exact (entry n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),nw,cr,η,nη,h⟩
  apply gh_positive_omega_union Z real th dc (W:=W)
  · intro n nw B cell
    obtain ⟨η,_,nη⟩ := cf.2.2 n nw
    exact parts n η B nw nη fun c => (cell c).trans (and_congr_right fun cr => row n η nw nη c cr)
  intro c
  constructor
  · intro ct
    have cr := tr c ct
    obtain ⟨u,v,uf,vf,uv⟩ := gh_adj_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
    have ur := (real.2 u).mpr (fn0_function_l K uf)
    have vr := (real.2 v).mpr (fn0_function_l K vf)
    obtain ⟨a,_,ua,b,bζ,vb,ab⟩ := (code u v c ur vr uv).mp ct
    obtain ⟨n,η,nw,nη,bη⟩ := strict b bζ
    exact ⟨cr,n,nw,(row n η nw nη c cr).mpr ⟨u,ur,v,vr,uv,b,bη,vb,a,ab,ua⟩⟩
  rintro ⟨cr,n,nw,nc⟩
  obtain ⟨η,_,nη⟩ := cf.2.2 n nw
  obtain ⟨u,ur,v,vr,uv,b,_,vb,a,ab,ua⟩ := (row n η nw nη c cr).mp nc
  exact (code u v c ur vr uv).mpr ⟨a,rank.output_mem_of_pairMember ua,ua,
    b,rank.output_mem_of_pairMember vb,vb,ab⟩

/-- User's exact cf-omega endpoint, conditional only on genuine positive
trees for the actual restricted comparisons (not on negative trees). -/
theorem gh_packed_rank_positive_of_true_cuts
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (th : Theta J R θ) (dc : Dc_d J w)
    (rank : M.IsSetFunctionFromTo J A R ζ) (tr : M.MemberSubset T R)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair w f g u v c →
      (M.mem c T ↔ GhRankLt (M:=M) ζ A u v))
    (cof : M.IsCofinality J w ζ)
    (parts : ∀ η B, M.mem η ζ →
      (∀ c, M.mem c B ↔ M.mem c R ∧ GhActualPackedCut (M:=M) w R f g A η c) →
      ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B) :
    ∃ κ, M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ T := by
  obtain ⟨C,co⟩ := cof.2.1
  exact gh_packed_rank_positive_of_cofinal_cuts Z real idx th dc rank tr code co
    (fun n η B nw nη => parts η B (co.2.2.2 n nw η nη))

#print axioms gh_actual_packed_cut_exists
#print axioms gh_packed_cut_at_representative
#print axioms gh_packed_rank_positive_of_cofinal_cuts
#print axioms gh_packed_rank_positive_of_true_cuts
end UltimateL.Intro.RankMarker
