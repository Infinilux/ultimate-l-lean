import UltimateL_WoodinGHNormIntrinsicSelected

/-! The arithmetic diagram may use its own numbering of triples of
finite words. Only the actual space of finite words and continuous
reductions enter intrinsic certificate admissibility. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_valid_basis_space_eq {b b' : Basis M} {R : M.Domain}
    (h : b.Valid Z R) (h' : b'.Valid Z R) : b'.w=b.w ∧ b'.T=b.T := by
  have w := h'.reals.1.eq_l Z.1 h.reals.1
  have f' : Fseq_space_d J b.w b.w b'.T := by simpa only [w] using h'.finite
  exact ⟨w,Z.1.eq_of_same_members _ _ fun s => (f' s).trans (h.finite s).symm⟩

/-- Transfer a genuinely selected certificate without changing x,f,g, H,
or the chart. The assumed real coding witnesses are converted back to
actual reductions and then recoded in the original basis. -/
theorem gh_norm_selected_basis_transfer {b b' : Basis M} {R x f g H : M.Domain}
    (bs : b.Valid Z R) (bs' : b'.Valid Z R) (a' : GhNormSelected Z (b:=b') R x f g H) :
    GhNormSelected Z (b:=b) R x f g H := by
  obtain ⟨eqw,eqT⟩ := gh_norm_valid_basis_space_eq Z bs bs'
  let eval := ghNormExternalEval ghNormActualWindowRead
  let pass := GhNormActualRaw Z eval b.w R b.T x f g
  let pass' := GhNormActualRaw Z eval b'.w R b'.T x f g
  have p : pass'=pass := by simp only [pass,pass',eqw,eqT]
  obtain ⟨B,P,S,β,D,t,a⟩ := a'
  refine ⟨B,P,S,β,D,t,?_⟩
  change GhNormCanonicalFrame Z R pass H B P S β D t
  have raw : pass H B β t := p ▸ a.legal_core
  have gen : GhNormGenuineFrame Z R b.T H B P S β D t := eqT ▸ a.genuine
  refine ⟨raw,gen,?_,?_⟩
  · intro r H' B' β' t' code e
    have rd : GhSignedReducible Z R b'.T H' H := eqT.symm ▸ gh_norm_cone_real_sound Z code
    obtain ⟨r',rr,c'⟩ := gh_read_cone Z bs' rd
    have e' : GhNormEligible Z R b'.T pass' H' B' β' t' := p.symm ▸ eqT.symm ▸ e
    exact eqT ▸ a.minimum_main r' H' B' β' t' ⟨rr,c'⟩ e'
  · intro r H' B' β' t' code rev e
    have rd : GhSignedReducible Z R b'.T H' H := eqT.symm ▸ gh_norm_cone_real_sound Z code
    obtain ⟨r',rr,c'⟩ := gh_read_cone Z bs' rd
    have e' : GhNormEligible Z R b'.T pass' H' B' β' t' := p.symm ▸ eqT.symm ▸ e
    exact eqT ▸ a.minimum_key r' H' B' β' t' ⟨rr,c'⟩ (eqT.symm ▸ rev) e'

#print axioms gh_norm_selected_basis_transfer
end UltimateL.Intro.RankMarker
