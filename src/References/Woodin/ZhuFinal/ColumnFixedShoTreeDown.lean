import ColumnFixedHCReadyHull
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

/-- Actual Shoenfield rank step: a true set tree already in an inner
ZF+DC model cannot acquire its first branch through a full-member
outer map. The old well-founded rank is an actual ordinal function,
not an external well-foundedness assumption. Arbitrary set alphabet. -/
theorem fixed_tree_branch_down {w A L T : N.Domain}
    (hw : N.IsOmega w) (dc : Dc_d I w)
    (space : Fseq_space_d I w A L) (tree : Tree_d L T)
    {f : M.Domain} (ff : M.IsSetFunctionFromTo J f (e.map w) (e.map A))
    (branch : Branch_d (e.map L) (e.map T) f) :
    ∃g,N.IsSetFunctionFromTo I g w A∧Branch_d L T g := by
  apply Classical.byContradiction
  intro no
  obtain ⟨α,H,rank⟩ := tree_rank_l W hw dc space tree (fun g gf gb=>no ⟨g,gf,gb⟩)
  let ρ : Env N 5 := ⟨fun i=>[w,A,T,α,H].get i,fun _=>w⟩
  let φ := cg_rank0_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have rs : Formula.satisfies ρ φ := (cg_rank0_sat_l K ρ ..).mpr rank
  have up := (delta0_image_l e.map e.inj e.full (cg_rank0_delta_l ..) ρ).mp rs
  have rk : Cg_rank_d (e.map w) (e.map A) (e.map T) (e.map α) (e.map H) :=
    (cg_rank0_sat_l K' (image_env_l e.map ρ) ..).mp up
  have hw' := image_omega_kp_l e.map e.inj e.full W K' hw
  have fs := image_fseq_l W Z e.map e.inj e.full hw hw' space
  have tr : Tree_d (e.map L) (e.map T) := by
    refine ⟨?_,?_⟩
    · intro s st
      obtain ⟨a,at',rfl⟩ := (e.full T s).mp st
      exact e.mem.mpr (tree.1 a at')
    · intro s st t tl sub
      obtain ⟨a,at',rfl⟩ := (e.full T s).mp st
      obtain ⟨b,bl,rfl⟩ := (e.full L t).mp tl
      exact e.mem.mpr (tree.2 a at' b bl (fun z zb=>e.mem.mp (sub (e.map z) (e.mem.mpr zb))))
  exact rk.no_branch_l Z hw' fs tr ff branch

#print axioms fixed_tree_branch_down
end UltimateL.RouteCol
