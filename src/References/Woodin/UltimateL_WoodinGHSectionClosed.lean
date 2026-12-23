import UltimateL_WoodinGHSectionLabels

/-! The node tests in the projected section depend on a finite prefix of the input real. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
variable {δ ν ρ : M.Domain}
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (tree : Tree_d (M := M) H T)
variable {α β γ q p e : M.Domain}
    (hw : M.IsOmega w)
    (size : M.CardinalLessOrEqual J T ν) (ord : M.IsOrdinal ν)
    (all : ∀ δ, M.IsOrdinal δ → GhUnionClosed Z w R θ δ)

include real ad dc th in
theorem gh_pc_universe : GhPointclass Z w R θ (fun _ => True) := by
  obtain ⟨z,e,_⟩ := real.1.1.1
  exact gh_pc_true Z real ad dc th (h := fun x => M.mem x z)
    ⟨z,gh_presented_empty Z real ad dc th e,fun _ _ => Iff.rfl⟩

include Z hw in
theorem gh_fits_real_closed : GhUnaryClosed (M := M) w (GhFitsReal (M := M) w Q s) := by
  intro x _ approx
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨_,_,_,n,nw,sf,_⟩ := approx z zw
  obtain ⟨v,_,agree,l,_,sf',hit⟩ := approx n nw
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sf').2.1
  exact ⟨n,nw,sf,fun i hi a aw ia => hit i hi a aw ((agree i hi a).mp ia)⟩

include real ad dc th in
theorem gh_pc_fits_real : GhPointclass Z w R θ (GhFitsReal (M := M) w Q s) := by
  obtainₛ A,law := ⟪x ∈ R | GhFitsReal(w,Q,s,x)⟫
  exact gh_pc_closed Z real ad dc th (gh_pc_universe Z real ad dc th) (A := A)
    (fun x xf => (law x).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K xf))))
    (gh_fits_real_closed Z real.1)

include real ad dc th in
theorem gh_pc_grows : GhPointclass Z w R θ (fun x => GhGrows (M := M) w Q x s t) := by
  obtainₛ A,law := ⟪x ∈ R | GhGrows(w,Q,x,s,t)⟫
  refine gh_pc_closed Z real ad dc th (gh_pc_universe Z real ad dc th) (A := A)
    (fun x xf => (law x).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K xf)))) ?_
  intro x xf approx
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨_,_,_,sub,ne,_⟩ := approx z zw
  refine ⟨sub,ne,gh_fits_real_closed Z real.1 x xf ?_⟩
  intro i iw
  obtain ⟨y,yf,eq,_,_,hit⟩ := approx i iw
  exact ⟨y,yf,eq,hit⟩

#print axioms gh_pc_universe
#print axioms gh_fits_real_closed
#print axioms gh_pc_fits_real
#print axioms gh_pc_grows
end UltimateL.Intro.RankMarker
