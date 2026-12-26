import UltimateL_WoodinGHNormFragmentCollapse
import UltimateL_WoodinGHNormCondensationTape
import UltimateL_WoodinGHNormMicroTape

/-! A single explicit finite query list preserves the seeded Jensen
level, the precise same-index successor microstep, and subsethood of
the reals in both directions under the actual fragment collapse. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1600000

noncomputable def ghNormLevelBlock : Formula 1 5 :=
  ghNormLevelTape_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
theorem gh_norm_level_block_closed : ghNormLevelBlock.FreeClosed :=
  ghNormLevelTape_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

noncomputable def ghNormMicroBlock : Formula 1 7 :=
  .conj (ghNormMicroTape_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (rd_entry0_m (.bound 5) (.bound 6) (.bound 4))
theorem gh_norm_micro_block_closed : ghNormMicroBlock.FreeClosed :=
  ⟨ghNormMicroTape_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

noncomputable def ghNormSubsetBlock : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
theorem gh_norm_subset_block_closed : ghNormSubsetBlock.FreeClosed := (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩

noncomputable def ghNormTapeQueries : Lr_family :=
  ghPureQueries ghNormLevelBlock gh_norm_level_block_closed ++
    (ghPureQueries ghNormMicroBlock gh_norm_micro_block_closed ++ ghPureQueries ghNormSubsetBlock gh_norm_subset_block_closed)

variable {R S U A H G C F : M.Domain} {extra : List M.Domain} {Φ : Lr_family}
variable (fr : GhNormRealFragment Z R S U A H G extra Φ) (ta : M.TransitiveSet A)
variable (co : GhNormFragmentCopy (M:=M) S H C F) (inc : ∀ q∈ghNormTapeQueries,q∈Φ)

include Z fr ta co inc in
theorem GhNormFragmentCopy.level {w a V L b V' L' : M.Domain}
    (hw : M.IsOmega w) (wF : Rd_entry_d w w F) (ab : Rd_entry_d a b F)
    (vv : Rd_entry_d V V' F) (ll : Rd_entry_d L L' F) (old : GhNormLevelTape (M:=M) w S a V L) : Ja_d S b V' := by
  have read (v : Fin 5 → M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormLevelBlock ↔
      GhNormLevelTape (M:=M) (v 0) (v 1) (v 2) (v 3) (v 4) := by
    unfold ghNormLevelBlock
    exact ghNormLevelTape_sat_l Z Z.1 Z _ _ _ _ _ _
  let a₀ := fun i : Fin 5=>[w,S,a,V,L].get i
  let b₀ := fun i : Fin 5=>[w,S,b,V',L'].get i
  apply gh_norm_level_tape_sound Z hw
  exact (read b₀).mp ((fr.transfer Z ta co ghNormLevelBlock gh_norm_level_block_closed
    (gh_norm_level_tape_delta ..) (fun q h=>inc q (List.mem_append_left _ h))
    a₀ b₀ (Fin.cases wF (Fin.cases co.seed (Fin.cases ab (Fin.cases vv (Fin.cases ll (fun i=>i.elim0))))))).mp
    ((read a₀).mpr old))

include Z fr ta co inc in
theorem GhNormFragmentCopy.micro {e n i V D L X V' D' L' X' : M.Domain}
    (ee : Rd_entry_d e e F) (nn : Rd_entry_d n n F) (ii : Rd_entry_d i i F)
    (vv : Rd_entry_d V V' F) (dd : Rd_entry_d D D' F) (ll : Rd_entry_d L L' F)
    (xx : Rd_entry_d X X' F) (old : GhNormMicroTape (M:=M) e n V D L) (ix : Rd_entry_d i X L) :
    GhNormMicroTape (M:=M) e n V' D' L' ∧ Rd_entry_d i X' L' := by
  have read (v : Fin 7 → M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormMicroBlock ↔
      GhNormMicroTape (M:=M) (v 0) (v 1) (v 2) (v 3) (v 4) ∧ Rd_entry_d (v 5) (v 6) (v 4) := by
    simp only [ghNormMicroBlock,Formula.satisfies_conj_iff,ghNormMicroTape_sat_l Z Z.1,rd_entry0_sat_l Z.1];rfl
  let a₀ := fun j : Fin 7=>[e,n,V,D,L,i,X].get j
  let b₀ := fun j : Fin 7=>[e,n,V',D',L',i,X'].get j
  exact (read b₀).mp ((fr.transfer Z ta co ghNormMicroBlock gh_norm_micro_block_closed
    (.conj (gh_norm_micro_tape_delta ..) (rd_entry0_delta_l ..))
    (fun q h=>inc q (List.mem_append_right _ (List.mem_append_left _ h))) a₀ b₀
    (Fin.cases ee (Fin.cases nn (Fin.cases vv (Fin.cases dd (Fin.cases ll (Fin.cases ii
      (Fin.cases xx (fun j=>j.elim0))))))))).mp ((read a₀).mpr ⟨old,ix⟩))

include Z fr ta co inc in
theorem GhNormFragmentCopy.subset_up {y z : M.Domain} (rS : M.mem R S)
    (link : Rd_entry_d y z F) (zr : M.MemberSubset z R) : M.MemberSubset y R := by
  let a₀ := fun j : Fin 2=>[y,R].get j
  let b₀ := fun j : Fin 2=>[z,R].get j
  have read (v : Fin 2 → M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormSubsetBlock ↔ M.MemberSubset (v 0) (v 1) :=
    Formula.satisfies_subset_iff _ _ _
  exact (read a₀).mp ((fr.transfer Z ta co ghNormSubsetBlock gh_norm_subset_block_closed (.atom ..)
    (fun q h=>inc q (List.mem_append_right _ (List.mem_append_right _ h))) a₀ b₀
    (Fin.cases link (Fin.cases (co.fixes R rS) (fun j=>j.elim0)))).mpr ((read b₀).mpr zr))

#print axioms GhNormFragmentCopy.level
#print axioms GhNormFragmentCopy.micro
#print axioms GhNormFragmentCopy.subset_up
end UltimateL.Intro.RankMarker
