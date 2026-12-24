import UltimateL_WoodinGHInfinitaryNetwork

/-! Pointwise interpretation of the ordinal levels. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

variable {w Q F T S d Λ z o U a b s t i j E N₀ B x V A : M.Domain}
variable (g : GhLevelDiagram (M:=M) w Q F T S d Λ z o U E N₀ B) (ne : z≠o)
    (ev : Bsem_d I U E N₀ B x V)

include Z g ne ev in
private theorem terminal (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F) (words : Fseq_space_d I w w S)
    (xf : M.IsSetFunctionFromTo I x w w) (sec : Mh_section_d w Q T x A)
    (au : M.mem a U) (p : GhLev (M:=M) a o s Λ) : M.mem a V ↔ ¬ M.mem s A := by
  have sf := (gh_lev_bounds g.space au p).2.1
  have outside : ¬ M.mem a N₀ := by
    intro an
    rcases ((g.neg a).mp an).2 with ⟨_,_,r⟩|⟨_,_,il,r⟩
    · exact ne (gh_lev_unique r p).1
    · exact KP.mem_irrefl_d K Λ ((gh_lev_unique r p).2.2 ▸ il)
  rw [bsem_node_l I ev au,← gh_mismatch_iff Z hw fs words xf sec sf]
  constructor
  · rintro (⟨v,av,vx⟩|⟨an,_⟩|⟨_,b,_,ba,_⟩)
    · obtain ⟨_,vs,_,q,h⟩ := (g.lit a v).mp av
      obtain ⟨_,rfl,_⟩ := gh_lev_unique p q
      exact ⟨v,vs,h,vx⟩
    · exact (outside an).elim
    · exact (gh_terminal_no_edge Z g ne p ba).elim
  · rintro ⟨v,vs,miss,vx⟩
    exact .inl ⟨v,(g.lit a v).mpr ⟨au,vs,s,p,miss⟩,vx⟩

include Z g ev in
private theorem neg_eval (au : M.mem a U) (tag : GhLevNeg (M:=M) z o Λ a)
    (no : ∀ s, ¬ GhLev (M:=M) a o s Λ) :
    M.mem a V ↔ ¬ ∃ b, M.mem b U ∧ Rd_entry_d b a E ∧ M.mem b V := by
  have an := (g.neg a).mpr ⟨au,tag⟩
  rw [bsem_node_l I ev au]
  constructor
  · rintro (⟨v,av,_⟩|⟨_,n⟩|⟨u,_⟩)
    · obtain ⟨_,_,s,p,_⟩ := (g.lit a v).mp av
      exact (no s p).elim
    · exact n
    · exact (u.1 an).elim
  · exact fun n => .inr (.inl ⟨an,n⟩)

include Z g ne ev in
private theorem failure (zw : M.mem z w) (od : M.IsOrdinal d) (ld : M.mem Λ d)
    (au : M.mem a U) (p : GhLev (M:=M) a o s i) (il : M.mem i Λ) :
    M.mem a V ↔ ¬ ∃ t, M.mem t F ∧ Tb_step_d w Q s t ∧ GhSurvives (M:=M) z V t i := by
  have key := neg_eval Z g ev au (.inr ⟨s,i,il,p⟩)
    (fun _ h => KP.mem_irrefl_d K Λ ((gh_lev_unique p h).2.2 ▸ il))
  refine key.trans (not_congr ?_)
  constructor
  · rintro ⟨b,bu,ba,bv⟩
    rcases ((g.edge b a).mp ba).2.2 with ⟨_,_,_,h,_⟩|⟨_,t,_,h,k,_,step⟩
    · exact (ne (gh_lev_unique h p).1).elim
    · obtain ⟨_,rfl,rfl⟩ := gh_lev_unique p h
      exact ⟨t,(gh_lev_bounds g.space bu k).2.1,step,b,bv,k⟩
  · rintro ⟨t,tf,step,b,bv,k⟩
    have bu := (g.space b).mpr ⟨z,zw,t,tf,i,od.transitive Λ ld i il,k⟩
    exact ⟨b,bu,(g.edge b a).mpr ⟨bu,au,.inr ⟨s,t,i,p,k,il,step⟩⟩,bv⟩

include g ne ev in
theorem gh_level_law (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F) (words : Fseq_space_d I w w S)
    (xf : M.IsSetFunctionFromTo I x w w) (sec : Mh_section_d w Q T x A)
    (zw : M.mem z w) (ow : M.mem o w) (od : M.IsOrdinal d) (succ : M.SuccessorOf d Λ) :
    GhSurvivalLaw (M:=M) w Q F A d z V := by
  classical
  have ld := succ.predecessor_mem
  intro s sf i id'
  have below {j} (ji : M.mem j i) : M.mem j Λ := by
    rcases (succ i).mp id' with il|eq
    · exact (od.mem ld).transitive i il j ji
    · exact (eq j).mp ji
  have eval {a} (p : GhLev (M:=M) a z s i) :=
    neg_eval Z g ev ((g.space a).mpr ⟨z,zw,s,sf,i,id',p⟩) (.inl ⟨s,i,p⟩)
      (fun _ h => ne (gh_lev_unique p h).1)
  constructor
  · rintro ⟨a,av,p⟩
    have au := (g.space a).mpr ⟨z,zw,s,sf,i,id',p⟩
    have no := (eval p).mp av
    constructor
    · apply Classical.byContradiction
      intro miss
      obtain ⟨b,k⟩ := gh_level_exists Z o s Λ
      have bu := (g.space b).mpr ⟨o,ow,s,sf,Λ,ld,k⟩
      exact no ⟨b,bu,(g.edge b a).mpr ⟨bu,au,.inl ⟨s,i,Λ,p,k,.inl rfl⟩⟩,
        (terminal Z g ne ev hw fs words xf sec bu k).mpr miss⟩
    · intro j ji
      apply Classical.byContradiction
      intro none
      obtain ⟨b,k⟩ := gh_level_exists Z o s j
      have bu := (g.space b).mpr ⟨o,ow,s,sf,j,od.transitive i id' j ji,k⟩
      exact no ⟨b,bu,(g.edge b a).mpr ⟨bu,au,.inl ⟨s,i,j,p,k,.inr ji⟩⟩,
        (failure Z g ne ev zw od ld bu k (below ji)).mpr none⟩
  · rintro ⟨sa,cont⟩
    obtain ⟨a,p⟩ := gh_level_exists Z z s i
    refine ⟨a,(eval p).mpr ?_,p⟩
    rintro ⟨b,bu,ba,bv⟩
    rcases ((g.edge b a).mp ba).2.2 with ⟨_,_,j,h,k,lt⟩|⟨_,_,_,h,_⟩
    · obtain ⟨_,rfl,rfl⟩ := gh_lev_unique p h
      rcases lt with rfl|ji
      · exact (terminal Z g ne ev hw fs words xf sec bu k).mp bv sa
      · exact (failure Z g ne ev zw od ld bu k (below ji)).mp bv (cont j ji)
    · exact ne (gh_lev_unique p h).1

#print axioms gh_level_law
end UltimateL.Intro.RankMarker
