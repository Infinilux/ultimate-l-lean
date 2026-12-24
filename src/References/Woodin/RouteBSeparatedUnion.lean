import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.Tactic.DSL

/-! A union of genuinely separated tree pieces has no spurious branches.
The prefix which fixes the piece may depend on the branch and need not be
bounded by a common standard natural. This is a purely internal ZF lemma. -/
namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Descriptive InnerModel
open YesMetaZFC.SetTheory.LargeCardinal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w Q H A T U C p q : M.Domain}

private theorem prefix_le_of_domain_le {p u n m : M.Domain}
    (fp : M.IsSetFunctionFromTo I p n Q) (fu : M.IsSetFunctionFromTo I u m Q)
    (fq : M.IsSetFunction I q) (pq : M.MemberSubset p q) (uq : M.MemberSubset u q)
    (le : M.MemberSubset n m) : M.MemberSubset p u := by
  intro z hz
  obtain ⟨i,a,ha⟩ := fp.1.1 z hz
  have ia : M.PairMember I i a p := ⟨z,ha,hz⟩
  obtain ⟨b,_,ib⟩ := fu.2.2 i (le i (fp.input_mem_of_pairMember ia))
  have aq : M.PairMember I i a q := ⟨z,ha,pq z hz⟩
  obtain ⟨t,ht,tu⟩ := ib
  have bq : M.PairMember I i b q := ⟨t,ht,uq t tu⟩
  obtain rfl := fq.2 i a b aq bq
  exact I.unique ha ht ▸ tu

theorem prefixes_comparable (hw : M.IsOmega w) (space : Fseq_space_d I w Q H)
    (fq : M.IsSetFunctionFromTo I q w Q)
    (hp : M.mem p H) (hu : M.mem U H)
    (pq : M.MemberSubset p q) (uq : M.MemberSubset U q) :
    M.MemberSubset p U ∨ M.MemberSubset U p := by
  obtain ⟨n,nw,fp⟩ := (space p).mp hp
  obtain ⟨m,mw,fu⟩ := (space U).mp hu
  have on := (hw.isOrdinal K).mem nw
  have om := (hw.isOrdinal K).mem mw
  rcases KP.ordinal_trichotomy_l K on om with eq|nm|mn
  · exact .inl (prefix_le_of_domain_le Z fp fu fq.1 pq uq (eq ▸ fun _ h => h))
  · exact .inl (prefix_le_of_domain_le Z fp fu fq.1 pq uq (om.transitive.memberSubset nm))
  · exact .inr (prefix_le_of_domain_le Z fu fp fq.1 uq pq (on.transitive.memberSubset mn))

include Z in
/-- The actual union exists as a set and is prefix-closed. -/
theorem separated_union_tree (all : ∀ t, M.mem t C → Tree_d H t) :
    ∃ S, Tree_d H S ∧ ∀ p, M.mem p S ↔ ∃ t, M.mem t C ∧ M.mem p t := by
  obtainₛ S,read := ⟪p ∈ H | ∃ t ∈ C, p ∈ t⟫ using I
  have law p : M.mem p S ↔ ∃ t, M.mem t C ∧ M.mem p t :=
    (read p).trans ⟨And.right,fun ⟨t,tc,pt⟩ => ⟨(all t tc).1 p pt,t,tc,pt⟩⟩
  exact ⟨S,⟨fun p ps => ((read p).mp ps).1,
    fun p ps r rh rp => by
      obtain ⟨t,tc,pt⟩ := (law p).mp ps
      exact (law r).mpr ⟨t,tc,(all t tc).2 p pt r rh rp⟩⟩,law⟩

/-- If one finite prefix of a branch determines its tree, the whole
branch through the union is a branch through a single original tree. -/
theorem branch_separated_union (hw : M.IsOmega w) (space : Fseq_space_d I w Q H)
    (all : ∀ t, M.mem t C → Tree_d H t)
    (read : ∀ p, M.mem p T ↔ ∃ t, M.mem t C ∧ M.mem p t)
    (fq : M.IsSetFunctionFromTo I q w Q)
    (fixed : ∃ p, M.mem p H ∧ M.MemberSubset p q ∧
      ∀ t u, M.mem t C → M.mem u C → M.mem p t → M.mem p u → t = u) :
    Branch_d H T q ↔ ∃ t, M.mem t C ∧ Branch_d H t q := by
  constructor
  · intro branch
    obtain ⟨p,ph,pq,one⟩ := fixed
    obtain ⟨t,tc,pt⟩ := (read p).mp (branch p ph pq)
    refine ⟨t,tc,fun s sh sq => ?_⟩
    rcases prefixes_comparable Z hw space fq ph sh pq sq with ps|sp
    · obtain ⟨u,uc,su⟩ := (read s).mp (branch s sh sq)
      have pu := (all u uc).2 s su p ph ps
      exact (one u t uc tc pu pt) ▸ su
    · exact (all t tc).2 p pt s sh sp
  · rintro ⟨t,tc,b⟩ p ph pq
    exact (read p).mpr ⟨t,tc,b p ph pq⟩

/-- Projection of the union, on one actual common alphabet. No choice
of a branch from infinitely many components is needed. -/
theorem projection_separated_union (hw : M.IsOmega w) (space : Fseq_space_d I w Q H)
    (all : ∀ t, M.mem t C → Tree_d H t)
    (read : ∀ p, M.mem p T ↔ ∃ t, M.mem t C ∧ M.mem p t)
    (fixed : ∀ q, M.IsSetFunctionFromTo I q w Q → ∃ p,
      M.mem p H ∧ M.MemberSubset p q ∧
      ∀ t u, M.mem t C → M.mem u C → M.mem p t → M.mem p u → t = u) :
    ∀ x, Tp_projection_d I w A Q H T x ↔
      ∃ t, M.mem t C ∧ Tp_projection_d I w A Q H t x := by
  intro x
  constructor
  · rintro ⟨q,fq,b,proj⟩
    obtain ⟨t,tc,bt⟩ := (branch_separated_union Z hw space all read fq (fixed q fq)).mp b
    exact ⟨t,tc,q,fq,bt,proj⟩
  · rintro ⟨t,tc,q,fq,b,proj⟩
    exact ⟨q,fq,(branch_separated_union Z hw space all read fq (fixed q fq)).mpr ⟨t,tc,b⟩,proj⟩

#print axioms separated_union_tree
#print axioms prefixes_comparable
#print axioms branch_separated_union
#print axioms projection_separated_union
end UltimateL.HODSeat.RouteB

