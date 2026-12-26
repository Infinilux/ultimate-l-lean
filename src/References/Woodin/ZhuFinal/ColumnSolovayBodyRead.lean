import ColumnSolovayChartRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g E P T F x p z : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
      (Rd_entry_d a b P ↔ M.mem u v))

include real dc idx sub read wf edge in
theorem body_read (hne : ∃ a, M.mem a R) (ne : Nonempty {u // M.mem u T})
    (ψ : Rt_form_m 3) (sign : Bool) (n : Fin 8→M.Domain) (hr : ∀ i, M.mem (n i) R)
    (xr : M.mem x R) (pr : M.mem p R) (zr : M.mem z R)
    (η : Env (rt_model_l T ne) 8)
    (rows : ∀ i, Rd_entry_d (n i) (η.bound i).val F) :
    Rt_truth_d E R (chartBody ψ sign) (chartVector n (fun i=>[z,x,f,g,p].get i)) ↔
      Formula.satisfies η (extra ψ sign) ∧ GhRealRow Z w R P (n 3) x ∧
      GhRealRow Z w R P (n 4) f ∧ GhRealRow Z w R P (n 5) g ∧
      GhRealRow Z w R P (n 6) p ∧ GhRealRow Z w R P (n 7) z := by
  let v := chartVector n (fun i=>[z,x,f,g,p].get i)
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have raw := raw_named_read Z real idx sub read wf edge hne ne
    (extra ψ sign) (extra_closed ψ sign) 10 11 nameSlots v rfl rfl η (fun i=>by
      change Rd_entry_d (chartVector n _ (nameSlots i)) _ _
      rw [chartVector_name]
      exact rows i)
  have r3 := rowAt_read Z real dc idx sub read v 3 9 rfl rfl (hr 3) xr
  have r4 := rowAt_read Z real dc idx sub read v 4 10 rfl rfl (hr 4) fr
  have r5 := rowAt_read Z real dc idx sub read v 5 11 rfl rfl (hr 5) gr
  have r6 := rowAt_read Z real dc idx sub read v 6 12 rfl rfl (hr 6) pr
  have r7 := rowAt_read Z real dc idx sub read v 7 8 rfl rfl (hr 7) zr
  simp only [chartBody,Rt_truth_d]
  exact and_congr raw (and_congr r3 (and_congr r4 (and_congr r5 (and_congr r6 r7))))

#print axioms body_read
end EmptyBasis
end UltimateL.Intro.RankMarker
