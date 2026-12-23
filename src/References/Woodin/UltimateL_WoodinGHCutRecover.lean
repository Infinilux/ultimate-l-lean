import UltimateL_WoodinGHCutHistory

/-! Uniqueness for external histories. A graph can have been supplied in
a much larger carrier. Its bounding set need not belong to the cut. -/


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

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

variable (φ : S1_binary 1)
    (single : ∀ T f y z : M.Domain, φ.schema.denote (ja_env_l T) f y → φ.schema.denote (ja_env_l T) f z → y = z)
    (spread : GhClubSpreads φ S κ)

include Z in
theorem gh_cut_agree {H D i : M.Domain}
    (fn : Fn0_d a B F) (hn : Fn0_d a D H) (oa : M.IsOrdinal a)
    (ia : M.mem i a) (old : ∀ j, M.mem j i → ∀ y, Rd_entry_d j y F → Rd_entry_d j y H)
    (r : M.IsRestrictionOf J T H i) : M.IsRestrictionOf J T F i := by
  refine ⟨r.1,fun j y => (r.2 j y).trans (and_congr_right fun ji => ⟨fun jy => ?_,old j ji y⟩)⟩
  obtain ⟨z,_,jz⟩ := fn.2.1 j (oa.transitive i ia j ji)
  exact (fn0_function_l K hn).1.2 j z y (old j ji z jz) jy ▸ jz

include hw wk reg tr ju single spread in
theorem gh_cut_history_mem (tu : M.mem T U) (ak : M.mem a κ) (fn : Fn0_d a B F)
    (runs : ∀ i, M.mem i a → ∀ y, Rd_entry_d i y F →
      ∀ G, M.IsRestrictionOf J G F i → φ.schema.denote (ja_env_l T) G y) :
    M.mem F U := by
  obtain ⟨H,D,hu,_,hn,works⟩ := gh_cut_steps Z hw wk reg tr ju φ single spread tu ak
  have eq : F = H := by
    apply Fn0_d.ext_l Z.1 fn hn
    obtainₛ Q,cut := ⟪i ∈ a | ∃ y ∈ B, rd_entry0_sat_l(i,y,F) ∧ ¬ rd_entry0_sat_l(i,y,H)⟫
    intro l la
    obtain ⟨y,yb,ly⟩ := fn.2.1 l la
    refine ⟨y,ly,Classical.byContradiction fun miss => ?_⟩
    obtain ⟨i,iq,min⟩ := KP.mem_minimal_exists_d K ⟨l,(cut l).mpr ⟨la,y,yb,ly,miss⟩⟩
    obtain ⟨ia,v,_,iv,no⟩ := (cut i).mp iq
    have oa := reg.isCardinal.1.mem ak
    obtain ⟨z,_,iz⟩ := hn.2.1 i ia
    obtain ⟨G,r,h⟩ := works i ia z iz
    have same := gh_cut_agree Z fn hn oa ia (fun j ji x jx =>
      Classical.byContradiction fun bad => min j ((cut j).mpr
        ⟨oa.transitive i ia _ ji,x,(fn.bound_l jx).2,jx,bad⟩) ji) r
    exact no (single T G z v h (runs i ia v iv G same) ▸ iz)
  exact eq.symm ▸ hu

#print axioms gh_cut_agree
#print axioms gh_cut_history_mem
end UltimateL.Intro.RankMarker
