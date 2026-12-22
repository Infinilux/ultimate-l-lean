import UltimateL_WoodinLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # Cofinal critical points with rank strength below the collapse cardinal

The local large-cardinal side of Steel's derived-model argument needs
strength above arbitrarily prescribed stages, with the *same* critical
point serving arbitrarily large target heights. Taking the Woodin budget
to be a constant graph forces its closed critical point above the
prescribed stage. These are actual rank embeddings on Vδ, not a claim
that an embedding of the full universe has already been manufactured.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- For each lower bound γ choose one critical point κ above it.
For *every* later requested strength ν<δ a closed witness at this κ
covers a rank V_L above ν. The predicate and source rank stay fixed. -/
theorem cofinal_rank_strength_for_steel {δ γ : M.Domain}
    (sc : Intro.SupercompactAt I δ) (pc : Wd_proper_d I) (low : M.mem γ δ) :
    ∃ w X A κ : M.Domain, M.IsOmega w ∧ V_d I δ X ∧ M.MemberSubset A X ∧
      M.mem γ κ ∧ M.mem κ δ ∧
      ∀ ν, M.mem ν δ → ∃ L R V N S B i k : M.Domain,
        M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧ M.IsRegularCardinal I L ∧
        M.IsStrongLimitCardinal I L ∧ V_d I L V ∧ Wd_closed_strength_d Z w κ L X R A V N S B i k := by
  have wd := UltimateL.Sealing.SC.woodin (C := C) sc pc
  obtain ⟨f,fn,constant⟩ := fn0_constant_l (ZF.modelsKP Z) (A := δ) low
  obtain ⟨w,X,_,A,κ,_,hw,hX,_,sub,_,_,kδ,_,closed,all⟩ :=
    woodin_budget_l C wd (fn0_function_l (ZF.modelsKP Z) fn) γ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := all γ low
  have wk := ed_critical_omega_l I Z hw h.embedding (v_transitive_l I hX) h.transitive h.critical
  have wδ := (v_ordinal_l I hX).transitive κ kδ w wk
  have above := closed w γ wk ((constant w γ).mpr ⟨wδ,rfl⟩)
  refine ⟨w,X,A,κ,hw,hX,sub,above,kδ,?_⟩
  intro ν hν
  obtain ⟨L,R,V,N,S,B,i,k,ld,kL,nL,_,reg,sl,rank,cert,_⟩ := all ν hν
  exact ⟨L,R,V,N,S,B,i,k,ld,kL,nL,reg,sl,rank,cert⟩

#print axioms cofinal_rank_strength_for_steel
end UltimateL.Intro.WeakCollapse
