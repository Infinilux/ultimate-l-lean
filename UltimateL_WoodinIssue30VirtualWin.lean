import UltimateL_WoodinIssue30VirtualSegment
/-!
# Issue 30: the very same winner remains least, for the entire old power set

The two readings need agree only through the given endpoint. The
argument changes neither the success predicate nor its parameters,
the quantifier over all old sets, the ordinal, or the winner.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_position_change (left right : UnarySchema 3) (addr : UnarySchema 2)
    {S H R ξ B : M.Domain}
    (labels : ∀ z, Issue30Label left S H ξ z ↔ Issue30Label right S H ξ z)
    (atLeft : Issue30Position left addr S H R ξ B) :
    Issue30Position right addr S H R ξ B := by
  obtain ⟨sub,⟨z,hz⟩,w,hw,total,correct⟩ := atLeft
  exact ⟨sub,⟨z,(labels z).mp hz⟩,w,hw,total,fun t ht => correct t ((labels t).mpr ht)⟩

include Z in
theorem issue30_win_change (left right : UnarySchema 3) (addr : UnarySchema 2)
    {S H R U x f g ξ B : M.Domain}
    (segment : ∀ η, M.mem η ξ ∨ η = ξ →
      ∀ z, Issue30Label left S H η z ↔ Issue30Label right S H η z)
    (win : Issue30Win (issue30PositionSchema left addr) S H R U x f g ξ B) :
    Issue30Win (issue30PositionSchema right addr) S H R U x f g ξ B := by
  obtain ⟨bu,atB,good,no⟩ := (issue30Position_win left addr Z.1).mp win
  refine (issue30Position_win right addr Z.1).mpr
    ⟨bu,issue30_position_change left right addr (segment ξ (.inr rfl)) atB,good,?_⟩
  intro η lt D du pos
  exact no η lt D du (issue30_position_change right left addr
    (fun z => (segment η (.inl lt) z).symm) pos)

theorem issue30_actual_segment {w L S H h ξ y : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (path : Issue30Path Z w L H h) (only : ∀ k, Issue30Path Z w L H k → h = k)
    (safe : Issue30Fence (M:=M) w S L)
    (hit : Issue30AtRank Z w S h ξ y) :
    ∀ η, M.mem η ξ ∨ η = ξ →
      ∀ z, Issue30Label issue30MarkSchema S H η z ↔ Issue30Label issue30VirtualSchema S H η z := by
  intro η le z
  obtain ⟨r,atR⟩ := issue30_rank_segment Z hit η le
  apply (issue30_mark_denote Z hw space path only S η z).trans
  apply Iff.trans _ (issue30_virtual_denote Z hw space path only S η z).symm
  apply Iff.trans _ (issue30_virtual_actual Z hw space safe path.1 atR z).symm
  exact ⟨fun atZ => issue30_rank_unique Z hw space path.1 safe atZ atR,fun eq => eq.symm ▸ atR⟩

theorem issue30_virtual_win (addr : UnarySchema 2) {w L S H h R U x f g ξ B : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (path : Issue30Path Z w L H h) (only : ∀ k, Issue30Path Z w L H k → h = k)
    (safe : Issue30Fence (M:=M) w S L)
    (win : Issue30Win (issue30PositionSchema issue30MarkSchema addr) S H R U x f g ξ B) :
    Issue30Win (issue30PositionSchema issue30VirtualSchema addr) S H R U x f g ξ B := by
  obtain ⟨_,pos,_,_⟩ := (issue30Position_win issue30MarkSchema addr Z.1).mp win
  obtain ⟨y,hy⟩ := pos.2.1
  have hit : Issue30AtRank Z w S h ξ y := (issue30_mark_denote Z hw space path only S ξ y).mp hy
  exact issue30_win_change Z _ _ _ (issue30_actual_segment Z hw space path only safe hit) win

#print axioms issue30_virtual_win
end UltimateL.Intro.WeakCollapse
