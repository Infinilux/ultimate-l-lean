import UltimateL_WoodinGHRudMemberTests

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ P F T : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

private theorem gh_image_four_closed (k : Ri_sym) : (ghRudImageMember_m k (.bound (0:Fin 4)) (.bound 1) (.bound 3)).FreeClosed := by
  cases k <;> simp [ghRudImageMember_m]
  all_goals apply ri_value_closed_l <;> rfl

set_option linter.unusedSimpArgs false in
private theorem gh_rud_four_closed (k : Rd_sym) : (ghRudBoundMember_m k (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).FreeClosed := by
  cases k with
  | pair => apply ghRudPairMem_m_freeClosed <;> rfl
  | diff => apply ghRudDiffMem_m_freeClosed <;> rfl
  | opair => apply ghRudOpairMem_m_freeClosed <;> rfl
  | triple => apply ghRudTripleMember_m_freeClosed <;> rfl
  | adj => apply ghRudAdjMem_m_freeClosed <;> rfl
  | union => apply ghRudUnionMem_m_freeClosed <;> rfl
  | fiber => apply rd_entry0_m_freeClosed <;> rfl
  | prod => exact gh_image_four_closed .prod
  | mid => exact gh_image_four_closed .mid
  | last => exact gh_image_four_closed .last
  | range => exact gh_image_four_closed .range
  | mem => exact gh_image_four_closed .mem
  | fibers => exact gh_image_four_closed .fibers

include real ad dc th in
theorem gh_four_named_rud_test {rel : M.Domain → M.Domain → Prop}
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (rel a b ↔ M.mem z y))
    (ep : GhBinaryTest Z w R θ rel)
    (decode : M.Domain → M.Domain) (read : ∀ a, M.mem a R → Rd_entry_d a (decode a) F)
    (k : Rd_sym) (v : M.Domain → Fin 4 → M.Domain) (nv : GhVariables (M:=M) w v) :
    GhPointclass Z w R θ (fun x => Rd_mem_d k (decode (v x 0)) (decode (v x 1)) (decode (v x 2)) (decode (v x 3))) := by
  let ρ : M.Domain → Env M 4 := fun x => ⟨decode ∘ v x,fun _ => T⟩
  have q := gh_exact_diagram_delta Z real ad dc th wf edge @ep decode read
    (gh_rud_mem_delta k (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)) (gh_rud_four_closed k)
    v nv ρ (fun _ _ _ => rfl)
  exact gh_pc_congr Z q (fun x _ => gh_rud_mem_read Z (ρ x) k _ _ _ _)

#print axioms gh_four_named_rud_test
end UltimateL.Intro.RankMarker
