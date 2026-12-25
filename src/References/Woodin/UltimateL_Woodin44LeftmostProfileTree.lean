import UltimateL_Woodin44ActualProfileTree
import UltimateL_WoodinGHWellorderedTree
import UltimateL_WoodinHCChartLeastStep

/-! Unconditional ZF compilation for a genuine ordinary source tree.
The leftmost core is a set obtained by separation on actual source
words. All branches are read in the same model. No tree representing
a new pointclass, rank tuple, countability hypothesis or ordinal
upper bound is supplied as a premise. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z

theorem gh_profile_word_ordinal {w α Q F : M.Domain} (hw : M.IsOmega w)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct J Q w α) (fs : Fseq_space_d J w Q F) :
    ∃ τ h, M.IsOrdinal τ ∧ M.IsSetInjectionFromTo J h F τ := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have large : ∃ τ, M.IsCardinal J τ ∧ M.mem w τ ∧ M.mem α τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ow op with same|wa|aw
    · obtain ⟨τ,ct,wt⟩ := ZF.exists_cardinalAbove Z J ow
      exact ⟨τ,ct,wt,same ▸ wt⟩
    · obtain ⟨τ,ct,at'⟩ := ZF.exists_cardinalAbove Z J op
      exact ⟨τ,ct,ct.1.transitive α at' w wa,at'⟩
    · obtain ⟨τ,ct,wt⟩ := ZF.exists_cardinalAbove Z J ow
      exact ⟨τ,ct,wt,ct.1.transitive w wt α aw⟩
  obtain ⟨τ,ct,wt,at'⟩ := large
  have inf : M.IsInfiniteCardinal J w τ :=
    ⟨ct,ZF.exists_inclusionInjection Z J (ct.1.transitive.memberSubset wt)⟩
  obtain ⟨h,inj⟩ := ZF.fseq_bound_l J Z hw inf (ZF.infinite_product_l J Z hw inf inf.2
    (ZF.exists_inclusionInjection Z J (ct.1.transitive.memberSubset at')) prod) fs
  exact ⟨τ,h,ct.1,inj⟩


/-- Every genuine negative input to an ordinal tree admits a native
section rank. Only wellordering of finite words is needed; no DC. -/
theorem gh_profile_rankable {w Q H T R B j γ : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w Q H) (tree : Tree_d H T)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B))
    (ord : M.IsOrdinal γ) (code : M.IsSetInjectionFromTo J j H γ)
    {y : M.Domain} (yr : M.mem y R) (ny : ¬ M.mem y B) :
    ∃ C β H', Mh_section_d w Q T y C ∧ Cg_rank_d w Q C β H' := by
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨C,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T y
  have no (b) (bf : M.IsSetFunctionFromTo J b w Q) (br : Branch_d H C b) : False := by
    have actual := (Mh_section_d.branch_l Z real.1 space sec bf yf).mp br
    exact ny ((old y yf).mp ⟨b,(mh_branch_iff_l Z real.1 space).mp actual⟩)
  obtain ⟨β,H',rank,_⟩ := gh_wellordered_tree_rank Z real.1 ord code space (sec.tree_l Z space tree) no
  exact ⟨C,β,H',sec,rank⟩

/-- A finite word lies in the core exactly when it is a prefix of the
actual leftmost branch of a positive real of the original projection.
The resulting tree can have additional limit branches but no new
projected real. -/
def GhActualLeftCore (w Q H T R B K₀ : M.Domain) : Prop :=
  ∀ p, M.mem p K₀ ↔ M.mem p H ∧ ∃ x b, M.mem x R ∧ M.mem x B ∧
    GhChartLeftmost Z w Q H T x b ∧ M.MemberSubset p b

theorem gh_actual_leftmost_core {w κ Q H T R B : M.Domain}
    (real : Baire_d J w R) (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (tree : Tree_d H T)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B)) :
    ∃ K₀, GhActualLeftCore Z w Q H T R B K₀ ∧ Tree_d H K₀ ∧ M.MemberSubset K₀ T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H K₀ x ↔ M.mem x B) := by
  obtainₛ K₀,read := ⟪p ∈ H | ∃ x b, x ∈ R ∧ x ∈ B ∧ GhChartLeftmost(w,Q,H,T,x,b) ∧ p ⊆ b⟫ using J
  have sub h (hk : M.mem h K₀) : M.mem h T := by
    obtain ⟨hh,_,b,_,_,left,hb⟩ := (read h).mp hk
    exact left.1.2.1 h hh hb
  have tr : Tree_d H K₀ := by
    refine ⟨fun h hk => tree.1 h (sub h hk),?_⟩
    intro p pk t th tp
    obtain ⟨_,x,b,xr,xb,left,pb⟩ := (read p).mp pk
    exact (read t).mpr ⟨th,x,b,xr,xb,left,fun v vt => pb v (tp v vt)⟩
  refine ⟨K₀,read,tr,sub,?_⟩
  intro x xf
  constructor
  · rintro ⟨b,bf,bp,bl⟩
    exact (old x xf).mp ⟨b,bf,fun s sh sb => sub s (bp s sh sb),bl⟩
  · intro xb
    obtain ⟨b,left⟩ := gh_chart_leftmost_exists Z real.1 ok pair space ((old x xf).mpr xb)
    exact ⟨b,left.1.1,fun p ph pb => (read p).mpr
      ⟨ph,x,b,(real.2 x).mpr (fn0_function_l K xf),xb,left,pb⟩,left.1.2.2⟩

/-- The word code is a free choice of ordering, not a fixed high
ordinal supplied as the new alphabet. This stronger version lets
the bound side select a convenient native source-word numbering. -/
theorem gh_actual_profile_at_word_code {w κ Q H T R B γ j : M.Domain}
    (real : Baire_d J w R) (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (tree : Tree_d H T)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B))
    (ord : M.IsOrdinal γ) (ij : M.IsSetInjectionFromTo J j H γ) :
    ∃ K₀ α Q' H' T', GhActualLeftCore Z w Q H T R B K₀ ∧ M.IsOrdinal α ∧
      GhActualProfileWidth Z w Q K₀ R B j α ∧ M.IsCartesianProduct J Q' w α ∧
      Fseq_space_d J w Q' H' ∧ Tree_d H' T' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q' H' T' x ↔ M.mem x B) := by
  obtain ⟨K₀,core,tr,_,read⟩ := gh_actual_leftmost_core Z real ok pair space tree old
  obtain ⟨α,Q',H',T',oa,wid,p,f,t,proj⟩ := gh_actual_profile_tree_from_rankability Z
    real pair space tr read ord ij (fun _ yr ny => gh_profile_rankable Z real space tr read ord ij yr ny)
  exact ⟨K₀,α,Q',H',T',core,oa,wid,p,f,t,proj⟩

/-- ENDPOINT ①. For every actual ordinal source tree, including the
UB-trace tree, produce a new ordinary tree for the identical set B:
the only coordinates are the collapse ordinals of the realized negative
rank profiles in the leftmost core. No theta bound or rankability
assumption is made, and the coder of old words is exhibited. -/
theorem gh_actual_leftmost_profile_tree {w κ Q H T R B : M.Domain}
    (real : Baire_d J w R) (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (tree : Tree_d H T)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B)) :
    ∃ K₀ γ j α Q' H' T', GhActualLeftCore Z w Q H T R B K₀ ∧ M.IsOrdinal γ ∧
      M.IsSetInjectionFromTo J j H γ ∧ M.IsOrdinal α ∧ GhActualProfileWidth Z w Q K₀ R B j α ∧
      M.IsCartesianProduct J Q' w α ∧ Fseq_space_d J w Q' H' ∧ Tree_d H' T' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q' H' T' x ↔ M.mem x B) := by
  obtain ⟨γ,j,ord,ij⟩ := gh_profile_word_ordinal Z real.1 ok pair space
  obtain ⟨K₀,α,Q',H',T',core,oa,wid,p,f,t,proj⟩ :=
    gh_actual_profile_at_word_code Z real ok pair space tree old ord ij
  exact ⟨K₀,γ,j,α,Q',H',T',core,ord,ij,oa,wid,p,f,t,proj⟩

#print axioms gh_actual_leftmost_profile_tree
end UltimateL.Intro.RankMarker
