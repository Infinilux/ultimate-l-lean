import UltimateL_WoodinGHMartinSourceLex
import UltimateL_WoodinGHMartinCommonScoreVectors
import UltimateL_WoodinGHMartinNestedCode
import UltimateL_WoodinGHMartinScoreThread
import UltimateL_WoodinGHMartinScoreMerge

/-! The source norm attached to a longer history need not be the
same norm as at its ancestor. For the actual length-lex source,
a single winning nonexpansive response at that history also
compares the profiles for any shorter source index. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e E P W δ J₀ Y N G H d m n V V' s σ φ A B C D : M.Domain}

private theorem align_values (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w) (cf : Fn0_d w w σ) {u a b : M.Domain}
    (one : GhMSValue Z w R n s e σ V u a) (two : GhMSValue Z w R n s e σ V' u b) :
    ∃ x, Rd_entry_d x a V ∧ Rd_entry_d x b V' := by
  obtain ⟨p,pr,x,xr,ps,xv,xa⟩ := one
  obtain ⟨p',pr',x',xr',ps',xv',xb'⟩ := two
  have fn {t} (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  obtain rfl := gh_martin_paste_unique Z (fn pr) (fn pr') ps ps'
  obtain rfl := gh_martin_eval_unique Z real idx num cf (fn pr) (fn xr) (fn xr') xv xv'
  exact ⟨x,xa,xb'⟩

theorem gh_martin_profile_shortens (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w) (source : GhMSOriginalSource Z w E P W δ J₀ Y N G H)
    (sub : M.MemberSubset d m) (low : Rd_entry_d d V N) (high : Rd_entry_d m V' N)
    (sf : Fn0_d w w σ) (pf : Fn0_d w w φ)
    (cTotal : M.IsSetFunctionFromTo J C R δ) (dTotal : M.IsSetFunctionFromTo J D R δ)
    (a : ∀ x r, Rd_entry_d x r A ↔ M.mem x R ∧ GhMSValue Z w R n s e σ V x r)
    (b : ∀ y r, Rd_entry_d y r B ↔ M.mem y R ∧ GhMSValue Z w R n s e φ V y r)
    (c : ∀ x r, Rd_entry_d x r C ↔ M.mem x R ∧ GhMSValue Z w R n s e σ V' x r)
    (h : ∀ y r, Rd_entry_d y r D ↔ M.mem y R ∧ GhMSValue Z w R n s e φ V' y r)
    (win : GhMSCompare Z w R C D) : GhMSCompare Z w R A B := by
  obtain ⟨f,fn,law⟩ := win
  refine ⟨f,fn,?_⟩
  intro x y α β xy xα yβ
  obtain ⟨xr,va⟩ := (a x α).mp xα
  obtain ⟨yr,vb⟩ := (b y β).mp yβ
  obtain ⟨γ,_,xγ⟩ := cTotal.2.2 x xr
  obtain ⟨ζ,_,yζ⟩ := dTotal.2.2 y yr
  obtain ⟨p,pα,pγ⟩ := align_values Z real idx num sf va ((c x γ).mp xγ).2
  obtain ⟨q,qβ,qζ⟩ := align_values Z real idx num pf vb ((h y ζ).mp yζ).2
  exact gh_ms_original_source_compare Z real.1 source sub low high pα qβ pγ qζ (law x y γ ζ xy xγ yζ)


/-- A real win's *stored* score inequality at an old descendant gives a
payoff-game comparison at that same descendant, but with the norm of
the fixed ancestor. This is the comparison needed for bypassing a new
child in the reverse induction, not the false equality of mixed norms. -/
theorem gh_martin_old_word_subcomparison {k u i X η F g h : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (source : GhMSOriginalSource Z w E P W δ J₀ Y N G H) (small : M.MemberSubset d m)
    (dv : Rd_entry_d d V N) (mv : Rd_entry_d m V' N)
    (sf : Fn0_d w w σ) (pf : Fn0_d w w φ) (ui : Rd_entry_d u i e) (ik : M.mem i k) (kw : M.mem k w)
    (uf : Fn0_d m w u) (sr : M.mem s R) (us : M.MemberSubset u s)
    (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F X η)
    (space : ∀ v, M.mem v X → M.IsSetFunctionFromTo J v R δ)
    (rule : ∀ p q a b, Rd_entry_d p a F → Rd_entry_d q b F → (GhMSCompare Z w R p q ↔ a=b ∨ M.mem a b))
    (gf : Fn0_d w η g) (hf : Fn0_d w η h)
    (one : ∀ i a, Rd_entry_d i a g → GhMSCommonCoordinate Z w R I e N X F σ i a)
    (two : ∀ i a, Rd_entry_d i a h → GhMSCommonCoordinate Z w R I e N X F φ i a)
    (win : GhMSVectorLE (M:=M) k g h)
    (a : ∀ x r, Rd_entry_d x r A ↔ M.mem x R ∧ GhMSValue Z w R m s e σ V x r)
    (b : ∀ y r, Rd_entry_d y r B ↔ M.mem y R ∧ GhMSValue Z w R m s e φ V y r) :
    GhMSCompare Z w R A B := by
  have cut := (ds_restrict_iff_l J (fn0_function_l K uf) ((real.2 s).mp sr).1).mpr us
  have unique d v v' (x : Rd_entry_d d v N) (y : Rd_entry_d d v' N) := source.table.1.2 _ _ _ x y
  have iw := real.1.transitive K k kw i ik
  obtain ⟨α,αη,iα⟩ := gf.2.1 i iw
  obtain ⟨β,βη,iβ⟩ := hf.2.1 i iw
  obtain ⟨C,cα,c⟩ := gh_ms_common_score_align Z real enum unique (one i α iα) ui uf cut mv
  obtain ⟨D,dβ,h'⟩ := gh_ms_common_score_align Z real enum unique (two i β iβ) ui uf cut mv
  have smaller := win i ik α β iα iβ
  have cmp : GhMSCompare Z w R C D := by
    apply (rule C D α β cα dβ).mpr
    rcases ord.compare_eq_l Z.1 αη βη with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d K β (smaller _ gt)).elim
  exact gh_martin_profile_shortens Z real idx enum.1.1 source small dv mv sf pf
    (space C (rank.input_mem_of_pairMember cα)) (space D (rank.input_mem_of_pairMember dβ)) a b c h' cmp

#print axioms gh_martin_old_word_subcomparison

#print axioms gh_martin_profile_shortens
end UltimateL.Intro.RankMarker
