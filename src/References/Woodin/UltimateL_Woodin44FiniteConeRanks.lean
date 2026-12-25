import UltimateL_Woodin44SectionFiniteHeight
/-! The finite bound may be local to a single actual named node,
not the entire negative section. Downward (toward children) closed
restrictions preserve the literal SectionHeight, and arbitrarily
long finite matching branches imply height at least actual ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem actual_child_closed_height_restriction {w C D G X : M.Domain}
    (edge : Edge_d J w C D) (wr : Wr_d J C D G) (sub : M.MemberSubset X C)
    (closed' : ∀ a b, M.mem a X → M.mem b C → Step_d J w a b → M.mem b X) :
    ∃ S F, Edge_d J w X S ∧ Wr_d J X S F ∧
      ∀ a α, Rd_entry_d a α F ↔ M.mem a X ∧ Rd_entry_d a α G := by
  obtain ⟨S,sedge⟩ := tree_edges_l J Z w X
  obtain ⟨F,res⟩ := ZF.exists_restriction Z J G X
  refine ⟨S,F,sedge,⟨res.isSetFunction wr.1,res.isDomainOf wr.2.1 sub,?_⟩,res.2⟩
  intro a α aα
  obtain ⟨aX,ag⟩ := (res.2 a α).mp aα
  refine ⟨(wr.2.2 a α ag).1,fun i => ((wr.2.2 a α ag).2 i).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,β,bC,ba,bβ,ib⟩
    have st := ((edge.2 a b).mp ba).2.2
    have bX := closed' a b aX bC st
    exact ⟨b,β,bX,(sedge.2 a b).mpr ⟨aX,bX,st⟩,(res.2 b β).mpr ⟨bX,bβ⟩,ib⟩
  · rintro ⟨b,β,bX,ba,bβ,ib⟩
    exact ⟨b,β,sub b bX,(edge.2 a b).mpr
      ⟨sub a aX,sub b bX,((sedge.2 a b).mp ba).2.2⟩,((res.2 b β).mp bβ).2,ib⟩

include Z in
/-- Local cone height: every actual descendant of root a may be
bounded in length by m while unrelated nodes of C have unbounded
length. The old true root rank is unchanged by this restriction. -/
theorem finite_section_rank_upper_cone {w Q H C S G m a n d α : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q H)
    (inside : M.MemberSubset C H) (edge : Edge_d J w C S) (wr : Wr_d J C S G)
    (mw : M.mem m w)
    (cut : ∀ b, M.mem b C → M.MemberSubset a b →
      ∃ k, M.mem k w ∧ Fn0_d k Q b ∧ (k=m ∨ M.mem k m))
    (nw : M.mem n w) (word : Fn0_d n Q a) (dw : M.mem d w)
    (add : M.IsOrdinalAddition J m n d) (aα : Rd_entry_d a α G) :
    α=d ∨ M.mem α d := by
  obtainₛ X,read := ⟪t ∈ C | a ⊆ t⟫
  have inc t (tX : M.mem t X) := ((read t).mp tX).1
  have close t u (tX : M.mem t X) (uC : M.mem u C) (st : Step_d J w t u) : M.mem u X := by
    obtain ⟨k,kw,tf⟩ := (space t).mp (inside t (inc t tX))
    obtain ⟨l,lw,uf⟩ := (space u).mp (inside u uC)
    have tu := ((tree_step_iff_l J Z hw kw lw tf uf).mp st).2
    exact (read u).mpr ⟨uC,fun p pa => tu p (((read t).mp tX).2 p pa)⟩
  obtain ⟨D,F,de,fwr,rank⟩ := actual_child_closed_height_restriction Z edge wr inc close
  have aX := (read a).mpr ⟨(wr.2.1 a).mpr ⟨α,aα⟩,fun _ => id⟩
  exact finite_section_rank_upper Z hw de fwr mw (fun t tX =>
    cut t (inc t tX) ((read t).mp tX).2) nw word dw add ((rank a α).mpr ⟨aX,aα⟩)

include Z in
/-- If every internal natural length at least n is attained by a
genuine branch in the root cone up to that length (the branch may
depend on m), then the literal root height is at least actual ω. -/
theorem unbounded_section_cone_rank {w Q C S G a n α : M.Domain}
    (hw : M.IsOmega w) (edge : Edge_d J w C S) (wr : Wr_d J C S G)
    (nw : M.mem n w) (word : Fn0_d n Q a) (aα : Rd_entry_d a α G)
    (reach : ∀ m, M.mem m w → (n=m ∨ M.mem n m) →
      ∃ b, M.IsSetFunctionFromTo J b w Q ∧ M.MemberSubset a b ∧
        ∀ t k, M.mem k w → (k=m ∨ M.mem k m) → Fn0_d k Q t →
          M.MemberSubset t b → M.mem t C) :
    w=α ∨ M.mem w α := by
  have ow := hw.isOrdinal K
  have no := ow.mem nw
  have αo := (wr.2.2 a α aα).1
  have all i (iw : M.mem i w) : M.mem i α := by
    obtain ⟨d,ds,dw⟩ := hw.1.2 i iw
    have do' := ow.mem dw
    obtain ⟨m,add,_⟩ := ZF.ordinalAddition_existsUnique Z J n do'
    have mw := ZF.ordinalAddition_mem_omega Z J hw nw dw add
    have nm := ZF.ordinalAddition_left_eq_or_mem Z J do' add
    obtain ⟨b,bf,sub,through⟩ := reach m mw nm
    have da := finite_section_rank_lower Z hw edge wr mw bf through nw nm word sub dw add aα
    exact da.elim (fun eq => eq ▸ ds.predecessor_mem)
      (fun lt => αo.transitive d lt i ds.predecessor_mem)
  rcases KP.ordinal_trichotomy_l K ow αo with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exact (KP.mem_irrefl_d K α (all α gt)).elim

#print axioms actual_child_closed_height_restriction
#print axioms finite_section_rank_upper_cone
#print axioms unbounded_section_cone_rank
end UltimateL.Intro.RankMarker
