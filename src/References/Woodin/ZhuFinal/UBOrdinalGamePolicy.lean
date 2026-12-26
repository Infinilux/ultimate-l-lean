import UBOrdinalGameArena
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate AttrMove / attrMove_m (w X F U B Q r s x) in M using Z, Z.1, I :=
  ⟪((s ∉ Q ∧ s ∉ U) → (∀ t ∈ F, fseq_end_sat_l(w,t,s,x) → t ∉ Q)) ∧
    ((s ∈ Q ∧ s ∈ U ∧ s ∉ B) → (∀ t ∈ F, fseq_end_sat_l(w,t,s,x) →
      (t ∈ Q ∧ ∀ i j, rd_entry0_sat_l(s,i,r) → rd_entry0_sat_l(t,j,r) → j ∈ i)))⟫

include Z in
/-- One actual set-function supplies both players' moves whenever
their associated rank/avoidance invariant is active; use least
legal ordinal. No family of strategies is selected. -/
theorem ordinal_policy {w X F J E B U Q H r a : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F)
    (oX : M.IsOrdinal X) (aX : M.mem a X)
    (attr : RankedAttractor Z F E B U Q H r)
    (er : ∀ s t, Rd_entry_d s t E ↔ M.mem s F ∧ M.mem t F ∧ OrdArenaEdge Z w X s t) :
    ∃ σ, Fn0_d F X σ ∧ ∀ s x, Rd_entry_d s x σ → AttrMove Z w X F U B Q r s x := by
  -- Keep the existing public parameter for compatibility.
  have _ := J
  have _ := hw
  have _ := space
  classical
  have total s (sF : M.mem s F) : ∃ x, M.mem x X ∧ AttrMove Z w X F U B Q r s x := by
    by_cases sQ : M.mem s Q
    · by_cases active : M.mem s U ∧ ¬ M.mem s B
      · obtain ⟨t,tQ,st,rank⟩ := attr.openInside s sQ active.2 active.1
        obtain ⟨_,tF,x,xX,endt⟩ := (er s t).mp st
        refine ⟨x,xX,fun h=>(h.1 sQ).elim,fun _ v vF endv=>?_⟩
        obtain rfl := fseq_end_rebuild_l I Z.1 endv endt
        exact ⟨tQ,rank⟩
      · exact ⟨a,aX,fun h=>(h.1 sQ).elim,fun h=>(active ⟨h.2.1,h.2.2⟩).elim⟩
    · by_cases sU : M.mem s U
      · exact ⟨a,aX,fun h=>(h.2 sU).elim,fun h=>(sQ h.1).elim⟩
      · obtain ⟨t,tF,st,ntQ⟩ := attr.closedOutside s sF sQ sU
        obtain ⟨_,_,x,xX,endt⟩ := (er s t).mp st
        refine ⟨x,xX,fun _ v vF endv=>?_,fun h=>(sQ h.1).elim⟩
        obtain rfl := fseq_end_rebuild_l I Z.1 endv endt
        exact ntQ
  have choose s (sF : M.mem s F) : ∃ x, M.mem x X ∧ AttrMove Z w X F U B Q r s x ∧
      ∀ y, M.mem y x → ¬ AttrMove Z w X F U B Q r s y := by
    obtain ⟨x,xX,h⟩ := total s sF
    obtainₛ A,cut := ⟪y ∈ X | AttrMove(w,X,F,U,B,Q,r,s,y)⟫
    obtain ⟨y,yA,min⟩ := KP.mem_minimal_exists_d K ⟨x,(cut x).mpr ⟨xX,h⟩⟩
    obtain ⟨yx,hy⟩ := (cut y).mp yA
    exact ⟨y,yx,hy,fun z zy hz=>min z ((cut z).mpr ⟨oX.transitive y yx z zy,hz⟩) zy⟩
  obtainₛ σ,sf,law := ⟪s ∈ F ↦ x ∈ X | x ∈ X ∧ AttrMove(w,X,F,U,B,Q,r,s,x) ∧
    ∀ y ∈ x, ¬ AttrMove(w,X,F,U,B,Q,r,s,y)⟫ using I
  case unique =>
    intro s sF x y hx hy
    rcases oX.compare_eq_l Z.1 hx.1 hy.1 with eq|xy|yx
    · exact eq
    · exact (hy.2.2 x xy hx.2.1).elim
    · exact (hx.2.2 y yx hy.2.1).elim
  exact ⟨σ,fn0_of_function_l K sf,fun s x sx=>((law s x).mp sx).2.2.1⟩

#print axioms ordinal_policy
end UltimateL.HODSeat.UBScaleSource
