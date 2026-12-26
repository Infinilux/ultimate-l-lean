import UltimateL_WoodinWilsonSeedChart

/-! # Tree projection through a lift of the bounded stage

The tree may first exist in the bounded forcing stage. Only its
alphabet has to come from the ground. The two checked squares keep the
pointwise seed collapse c separate from the elementary map j.
An actual common ambient with these squares is still required. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v l r g
variable {M : Structure.{u}} {N : Structure.{v}} {A : Structure.{l}}
  {B : Structure.{r}} {E : Structure.{g}}
variable {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "ZM" => ZFC.models_zf_l C
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)

/-- A lifted elementary map on the bounded stages transfers the actual
projection of a tree from its source stage, even when the tree itself
is not checked ground data. An old ordinal-label alphabet is enough:
its lifted chart is constructed from the ground seed. -/
theorem later_projection_of_checked_seed
    (ZA : A.Models ZF) (ZB : B.Models ZF) (ZE : E.Models ZF)
    (p : FullMap M A) (q : FullMap N B) (e : FullMap A E) (k : FullMap B E)
    {δ T₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T₀ j s)
    (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (vδ : V_d I δ V) (vt : M.mem V T₀)
    (J : A.Domain → B.Domain) (transport : BranchTransfer ZA ZB J)
    (lifted : ∀ a, J (p.map a) = q.map (j a))
    (checked : ∀ a, M.mem a T₀ → e.map (p.map a) = k.map (q.map (c a)))
    {H Y ω : M.Domain} (hY : M.mem Y T₀)
    (hw : M.IsOmega ω) (omegaBelow : M.mem ω δ)
    (alphabet : M.IsCartesianProduct I Y ω H)
    {F T : A.Domain}
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP ZA)) (p.map ω) (p.map Y) F)
    (target : Fseq_space_d (kp_pair_l (ZF.modelsKP ZE))
      (k.map (J (p.map ω))) (k.map (J (p.map Y))) (k.map (J F)))
    {x : E.Domain}
    (projection : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
      (e.map (p.map ω)) (e.map (p.map ω)) (e.map (p.map Y)) (e.map F) (e.map T) x) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
      (k.map (J (p.map ω))) (k.map (J (p.map ω))) (k.map (J (p.map Y))) (k.map (J F)) (k.map (J T)) x := by
  obtain ⟨chart,fn,read⟩ := cut.restriction ZN h hY
  have fnB := image_function_l (hEN := ZB.1) (hPN := KP.exists_pair (ZF.modelsKP ZB)) q.map q.inj q.full fn
  have fnE := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full fnB
  have hyEq := checked Y hY
  have labelFixed a (ha : M.mem a V) : e.map (p.map a) = k.map (J (p.map a)) := by
    rw [lifted a,checked a (cut.source _ vt _ ha),cut.fixed h sc vδ vt ha]
  have hωA := image_omega_kp_l p.map p.inj p.full ZM (ZF.modelsKP ZA) hw
  have prodA := image_product_l (hEN := ZA.1) (hPN := KP.exists_pair (ZF.modelsKP ZA)) p.map p.inj p.full alphabet
  have hωEq := labelFixed ω (ZF.v_ordinal_mem_l I ZM vδ omegaBelow)
  have nums a (ha : A.mem a (p.map ω)) : e.map a = k.map (J a) := by
    obtain ⟨n,hn,rfl⟩ := (p.full ω a).mp ha
    have hd := (UltimateL.Prelim.inaccessible C sc).1.isCardinal.1.transitive _ omegaBelow _ hn
    exact labelFixed n (ZF.v_ordinal_mem_l I ZM vδ hd)
  have fn' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (k.map (q.map chart))
      (e.map (p.map Y)) (k.map (J (p.map Y))) := by
    rw [hyEq,lifted Y]
    exact fnE
  apply later_projection_of_literal_chart_transport ZA ZB ZE e J transport k hωA prodA finite target
    hωEq nums fn' _ projection
  intro a ha
  obtain ⟨y,hy,rfl⟩ := (p.full Y a).mp ha
  have edge := (read (c y) (j y)).mpr
    ⟨(cut.at_mem hY _).mpr ⟨y,hy,rfl⟩,
      (cut.collapse.converse _ _).mpr (cut.graph _ (cut.source _ hY _ hy))⟩
  rw [checked y (cut.source _ hY _ hy),lifted y]
  exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP ZB)) ZE.1 _ _ _).mp
    ((image_entry_iff_l q.map q.inj q.full (KP.exists_pair (ZF.modelsKP ZN)) ZB.1 _ _ _).mp edge)

#print axioms later_projection_of_checked_seed

end UltimateL.Intro.WeakCollapse
