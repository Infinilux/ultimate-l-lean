import UltimateL_WoodinGHSectionClosed

/-! Pull back an ordinal closure bound along any injection of the node set. The argument uses the family of sets itself, without collecting presentations. -/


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

include real ad dc th size in
set_option maxHeartbeats 1800000 in
theorem gh_pc_node_intersection {test : M.Domain → M.Domain → Prop}
    (close : GhUnionClosed Z w R θ ν)
    (law : ∀ t, M.mem t T → ∀ x, M.mem x R → (Rd_entry_d t x W ↔ test t x))
    (each : ∀ t, M.mem t T → GhPointclass Z w R θ (test t)) :
    GhPointclass Z w R θ (fun x => ∀ t, M.mem t T → test t x) := by
  obtain ⟨F,inj⟩ := size
  obtainₛ V,un := ⟪ν ∪ R⟫
  obtainₛ G,_rel,read := ⟪i,x ∈ V | ∃ t ∈ T, rd_entry0_sat_l(t,i,F) ∧ ¬ rd_entry0_sat_l(t,x,W)⟫ using J
  have eq i (iv : M.mem i ν) x (xr : M.mem x R) :
      Rd_entry_d i x G ↔ ∃ t, M.mem t T ∧ Rd_entry_d t i F ∧ ¬ Rd_entry_d t x W :=
    (read _ _).trans ((and_iff_right ((un _).mpr (.inl iv))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  have levels i (iv : M.mem i ν) : GhPointclass Z w R θ (fun x => Rd_entry_d i x G) := by
    by_cases hit : ∃ t, M.mem t T ∧ Rd_entry_d t i F
    · obtain ⟨t,tt,ti⟩ := hit
      apply gh_pc_congr Z (gh_pc_not Z real ad dc th (each t tt))
      intro x xf
      have xr := (real.2 _).mpr (fn0_function_l K xf)
      refine (not_congr (law t tt x xr)).symm.trans (Iff.trans ?_ (eq i iv x xr).symm)
      refine ⟨fun h => ⟨t,tt,ti,h⟩,?_⟩
      rintro ⟨s,_,si,h⟩
      obtain rfl := inj.2 t s i ti si
      exact h
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_universe Z real ad dc th))
    intro x xf
    refine ⟨fun f => (f trivial).elim,fun ix _ => ?_⟩
    obtain ⟨t,tt,ti,_⟩ := (eq i iv x ((real.2 _).mpr (fn0_function_l K xf))).mp ix
    exact hit ⟨t,tt,ti⟩
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_union Z real close levels))
  intro x xf
  have xr := (real.2 _).mpr (fn0_function_l K xf)
  constructor
  · intro no t tt
    obtain ⟨i,iv,ti⟩ := inj.1.2.2 t tt
    exact (law t tt x xr).mp (Classical.byContradiction fun miss =>
      no ⟨i,iv,(eq i iv x xr).mpr ⟨t,tt,ti,miss⟩⟩)
  rintro yes ⟨i,iv,ix⟩
  obtain ⟨t,tt,_,no⟩ := (eq i iv x xr).mp ix
  exact no ((law t tt x xr).mpr (yes t tt))

#print axioms gh_pc_node_intersection
end UltimateL.Intro.RankMarker
