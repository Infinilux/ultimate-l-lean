import UltimateL_WoodinWilsonBranchLift
import UltimateL_CaptureProducts

/-! # Wilson branch transfer over a copied ground rank

For an old tree in a transitive rank, the seed's inverse collapse
supplies the literal label function. Checked commutation with the
cut inclusion identifies copies of its domain and entries in the
common ambient. The rank inclusion need not be elementary.
This treats trees already in the ground rank, not trees introduced
by forcing at the bounded collapse stage. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w g
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}} {E : Structure.{g}}
variable {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "ZM" => ZFC.models_zf_l C
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)

/-- The old branch can be new in the common extension. Its target-side
branch is obtained from the actual seed collapse and not assumed.
The checks for copied ground symbols commute; no equality of c with
j is imposed above the critical rank. -/
theorem later_projection_of_seed_rank
    (ZD : D.Models ZF) (ZE : E.Models ZF)
    (i : FullMap D M) (e : FullMap D E) (k : FullMap N E)
    {δ T₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T₀ j s)
    (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (vδ : V_d I δ V) (vt : M.mem V T₀)
    (comm : ∀ a, e.map a = k.map (c (i.map a)))
    {H Y F T ω : D.Domain} (hY : M.mem (i.map Y) T₀)
    (hw : D.IsOmega ω) (omegaBelow : M.mem (i.map ω) δ)
    (alphabet : D.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZD)) Y ω H)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP ZD)) ω Y F)
    (target : Fseq_space_d (kp_pair_l (ZF.modelsKP ZE))
      (k.map (j (i.map ω))) (k.map (j (i.map Y))) (k.map (j (i.map F))))
    {x : E.Domain}
    (projection : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
      (e.map ω) (e.map ω) (e.map Y) (e.map F) (e.map T) x) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
      (k.map (j (i.map ω))) (k.map (j (i.map ω))) (k.map (j (i.map Y)))
      (k.map (j (i.map F))) (k.map (j (i.map T))) x := by
  obtain ⟨chart,fn,read⟩ := cut.restriction ZN h hY
  have fn' := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    k.map k.inj k.full fn
  have omegaV := ZF.v_ordinal_mem_l I ZM vδ omegaBelow
  have omegaEq : e.map ω = k.map (j (i.map ω)) :=
    (comm ω).trans (congrArg k.map (cut.fixed h sc vδ vt omegaV))
  have digitEq n (hn : D.mem n ω) : e.map n = k.map (j (i.map n)) :=
    (comm n).trans (congrArg k.map (cut.fixed h sc vδ vt
      (ZF.v_ordinal_mem_l I ZM vδ
        ((UltimateL.Prelim.inaccessible C sc).1.isCardinal.1.transitive
          _ omegaBelow _ (i.mem.mpr hn)))))
  have move := BranchTransfer.comp ZM ZN (j := j) ZD
    (BranchTransfer.of_full_map ZD ZM i) (BranchTransfer.of_elementary ZM ZN j h.el)
  apply later_projection_of_literal_chart_transport ZD ZN ZE e (j ∘ i.map) move k hw
    alphabet finite target omegaEq digitEq (chart := k.map chart) ((comm Y).symm ▸ fn') _ projection
  intro y hy
  have yY : M.mem (i.map y) (i.map Y) := i.mem.mpr hy
  have edge := (read (c (i.map y)) (j (i.map y))).mpr
    ⟨(cut.at_mem hY _).mpr ⟨i.map y,yY,rfl⟩,
      (cut.collapse.converse _ _).mpr (cut.graph _ (cut.source _ hY _ yY))⟩
  exact (comm y).symm ▸
    (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP ZN)) ZE.1 _ _ _).mp edge

#print axioms later_projection_of_seed_rank

end UltimateL.Intro.WeakCollapse
