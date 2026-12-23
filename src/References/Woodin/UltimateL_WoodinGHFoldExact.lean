import UltimateL_WoodinGHFoldGraph

/-! For a genuine transitive presentation, every partial collapse is
correct wherever it gives a value. The induction is inside the model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable (tr : M.TransitiveSet T) (code : GhFoldCode (M:=M) T μ E R)

include Z tr code in
set_option maxHeartbeats 1700000 in
theorem gh_fold_exact (fold : GhFoldGraph (M:=M) μ R F)
    (xi : Rd_entry_d x i E) (iy : Rd_entry_d i y F) : x = y := by
  obtainₛ D,bad := ⟪t ∈ T | ∃ k u, rd_entry0_sat_l(t,k,E) ∧ rd_entry0_sat_l(k,u,F) ∧ ¬ GhEqual(t,u)⟫
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,ud,min⟩ := KP.mem_minimal_exists_d K
    ⟨x,(bad x).mpr ⟨(code.1.bound_l xi).1,i,y,xi,iy,ne⟩⟩
  obtain ⟨ut,k,v,uk,kv,neq⟩ := (bad u).mp ud
  have step := gh_fold_graph.mp fold k (code.1.bound_l uk).2 v kv
  have equal t j z (tu : M.mem t u) (tj : Rd_entry_d t j E) (jz : Rd_entry_d j z F) : t = z :=
    Classical.byContradiction fun h => min t ((bad t).mpr ⟨tr u ut t tu,j,z,tj,jz,h⟩) tu
  apply neq
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro tu
    obtain ⟨j,jm,tj⟩ := code.1.2.1 t (tr u ut t tu)
    obtain ⟨z,zv,jz⟩ := step.2 j jm ((code.2 u k uk j).mpr ⟨t,tu,tj⟩)
    exact (equal t j z tu tj jz).symm ▸ zv
  intro tv
  obtain ⟨j,_,jk,jt⟩ := step.1 t tv
  obtain ⟨z,zu,zj⟩ := (code.2 u k uk j).mp jk
  exact equal z j t zu zj jt ▸ zu

include Z tr code in
theorem gh_fold_next (fold : GhFoldGraph (M:=M) μ R F) (xi : Rd_entry_d x i E)
    (below : ∀ t, M.mem t x → ∀ j, Rd_entry_d t j E → Rd_entry_d j t F) :
    GhFoldStep (M:=M) μ R F i x ∧
      ∀ y, M.mem y x ↔ ∃ j, M.mem j μ ∧ Rd_entry_d j i R ∧ Rd_entry_d j y F := by
  have test y : M.mem y x ↔ ∃ j, M.mem j μ ∧ Rd_entry_d j i R ∧ Rd_entry_d j y F := by
    constructor
    · intro yx
      obtain ⟨j,jm,yj⟩ := code.1.2.1 y (tr x (code.1.bound_l xi).1 y yx)
      exact ⟨j,jm,(code.2 x i xi j).mpr ⟨y,yx,yj⟩,below y yx j yj⟩
    rintro ⟨j,_,ji,jy⟩
    obtain ⟨t,tx,tj⟩ := (code.2 x i xi j).mp ji
    exact gh_fold_exact Z tr code fold tj jy ▸ tx
  refine ⟨⟨fun y => (test y).mp,?_⟩,test⟩
  intro j _ ji
  obtain ⟨t,tx,tj⟩ := (code.2 x i xi j).mp ji
  exact ⟨t,tx,below t tx j tj⟩

#print axioms gh_fold_exact
#print axioms gh_fold_next
end UltimateL.Intro.RankMarker
