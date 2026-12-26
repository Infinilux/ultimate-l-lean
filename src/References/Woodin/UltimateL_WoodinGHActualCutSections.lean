import UltimateL_WoodinGHPackedRankCutUnion
import UltimateL_WoodinGHSteelTrangParameterCarrier
import UltimateL_WoodinGHCountableUnion

/-! What a bounded true rank comparison needs: unary cuts, not an
ordinal bound on the length of an unrelated comparison. For an internally
countable truncation only *separate* presentations of the unary lower
sets are needed, including the end cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g F η ζ B : M.Domain}

set_predicate GhTrueRankBelow / ghTrueRankBelow_m (F β x) in M :=
  ⟪∃ a ∈ β, rd_entry0_sat_l(x,a,F)⟫

private set_predicate GhRankStrip / ghRankStrip_m (w R f g F η β c) in M :=
  ⟪∃ u ∈ R, ∃ v ∈ R, GhCodePair(w,f,g,u,v,c) ∧
    GhTrueRankBelow(F,β,u) ∧ ¬ GhTrueRankBelow(F,β,v) ∧ GhTrueRankBelow(F,η,v)⟫

include Z in
private theorem range_separates {a b β : M.Domain}
    (ob : M.IsOrdinal b) (oβ : M.IsOrdinal β) (aβ : M.mem a β)
    (n : ¬M.mem b β) : M.mem a b := by
  rcases KP.ordinal_trichotomy_l K ob oβ with eq|lt|gt
  · exact eq ▸ aβ
  · exact (n lt).elim
  · exact ob.transitive β gt a aβ

private theorem cut_of_strip {β c : M.Domain} (oz : M.IsOrdinal ζ)
    (fn : M.IsSetFunctionFromTo J F R ζ) (oβ : M.IsOrdinal β)
    (h : GhRankStrip (M:=M) w R f g F η β c) :
    GhActualPackedCut (M:=M) w R f g F η c := by
  obtain ⟨u,ur,v,vr,uv,⟨a,aβ,ua⟩,n,b,bη,vb⟩ := h
  have n' : ¬M.mem b β := fun m => n ⟨b,m,vb⟩
  have ob := oz.mem (fn.output_mem_of_pairMember vb)
  exact ⟨u,ur,v,vr,uv,b,bη,vb,a,range_separates Z ob oβ aβ n',ua⟩

private theorem strip_of_cut {c : M.Domain} (fn : M.IsSetFunctionFromTo J F R ζ)
    (h : GhActualPackedCut (M:=M) w R f g F η c) :
    ∃ β, M.mem β η ∧ GhRankStrip (M:=M) w R f g F η β c := by
  obtain ⟨u,ur,v,vr,uv,b,bη,vb,a,ab,ua⟩ := h
  refine ⟨b,bη,u,ur,v,vr,uv,⟨a,ab,ua⟩,?_,b,bη,vb⟩
  rintro ⟨c,cb,vc⟩
  obtain rfl := fn.1.2 v c b vc vb
  exact KP.mem_irrefl_d K _ cb

private theorem presented_strip {β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (cutβ : GhPointclass Z w R θ (GhTrueRankBelow (M:=M) F β))
    (cutη : GhPointclass Z w R θ (GhTrueRankBelow (M:=M) F η)) :
    GhPointclass Z w R θ (GhRankStrip (M:=M) w R f g F η β) := by
  obtain ⟨_,_,coords⟩ := gh_coordinates Z real
  apply gh_pc_paired_image Z real ad dc th coords (gh_pc_unconditional_top Z real ad dc th)
  intro a b na nb
  exact gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th na cutβ)
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (gh_pc_subst Z real ad dc th nb cutβ))
      (gh_pc_subst Z real ad dc th nb cutη))

/-- For an internally countable nonempty η, separate presentations
of the literal unary sets {x | ρ(x)<β}, β≤η, give an actual positive
projection of the original packed two-place cut at η. No uniform family
of trees is an input. The enumeration is of η, not merely cofinal in ζ. -/
theorem gh_true_cut_of_countable_lower_sections
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (oz : M.IsOrdinal ζ) (fn : M.IsSetFunctionFromTo J F R ζ) (oη : M.IsOrdinal η)
    {e : M.Domain} (enum : M.IsSetFunctionFromTo J e w η) (onto : M.IsSetSurjectiveOnto J e w η)
    (lower : ∀ β, M.mem β η → GhPointclass Z w R θ (GhTrueRankBelow (M:=M) F β))
    (endCut : GhPointclass Z w R θ (GhTrueRankBelow (M:=M) F η))
    (actual : ∀ c, M.mem c B ↔ M.mem c R ∧ GhActualPackedCut (M:=M) w R f g F η c) :
    ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B := by
  obtainₛ L,un := ⟪w ∪ R⟫
  obtainₛ W,_rr,rd := ⟪n,c ∈ L | n ∈ w ∧ c ∈ R ∧ ∃ β, rd_entry0_sat_l(n,β,e) ∧
    GhRankStrip(w,R,f,g,F,η,β,c)⟫ using J
  have cells n (nw : M.mem n w) β (nβ : Rd_entry_d n β e) c (cr : M.mem c R) :
      Rd_entry_d n c W ↔ GhRankStrip (M:=M) w R f g F η β c := by
    constructor
    · intro h
      obtain ⟨_,_,_,_,b,nb,strip⟩ := (rd n c).mp h
      exact enum.1.2 n β b nβ nb ▸ strip
    · intro h
      exact (rd n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),nw,cr,β,nβ,h⟩
  have rows n (nw : M.mem n w) : GhPointclass Z w R θ (fun c => Rd_entry_d n c W) := by
    obtain ⟨β,bη,nβ⟩ := enum.2.2 n nw
    exact gh_pc_congr Z (presented_strip (f:=f) (g:=g) Z real ad dc th (lower β bη) endCut)
      fun c cf => (cells n nw β nβ c ((real.2 c).mpr (fn0_function_l K cf))).symm
  have joined := gh_pc_union Z real (gh_countable_union Z real ad dc th) rows
  have pos : GhPresented Z w R θ B := by
    apply gh_presented_of_pc Z real (fun c cb => ((actual c).mp cb).1)
    apply gh_pc_congr Z joined
    intro c cf
    have cr := (real.2 c).mpr (fn0_function_l K cf)
    refine Iff.trans ?_ ((actual c).trans (and_iff_right cr)).symm
    constructor
    · rintro ⟨n,nw,nc⟩
      obtain ⟨β,bη,nβ⟩ := enum.2.2 n nw
      exact cut_of_strip Z oz fn (oη.mem bη) ((cells n nw β nβ c cr).mp nc)
    · intro h
      obtain ⟨β,bη,strip⟩ := strip_of_cut Z fn h
      obtain ⟨n,nw,nβ⟩ := onto β bη
      exact ⟨n,nw,(cells n nw β nβ c cr).mpr strip⟩
  obtain ⟨_,_,p,_,_,op,tree,_⟩ := gh_two_suslin_of_presented Z real ad dc th pos
  exact ⟨p,op,tree⟩

#print axioms gh_true_cut_of_countable_lower_sections
end UltimateL.Intro.RankMarker
