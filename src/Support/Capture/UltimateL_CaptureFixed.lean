import UltimateL_CaptureCut
import YesMetaZFC.SetTheory.InaccessibleHierarchy

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

variable {s W' π σ : N.Domain} {c : M.Domain → N.Domain}

namespace CutCopy
variable (d : CutCopy M N T j s W' π σ c)
    (h : Seed C CN δ T j s)
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ)
    (vr : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ R)
    (rt : M.mem R T)

include sc vr in
theorem hereditary_small (xr : M.mem x R) : M.CardinalLess I x δ := by
  obtain ⟨ω,hw,_,above⟩ := sc.1
  obtain ⟨reg,strong,lim⟩ := inaccessible C sc
  obtain ⟨α,V,ad,rank,xv⟩ := (ZF.v_limit_mem_l I Z vr lim.2.2 x).mp xr
  obtain ⟨μ,md,⟨g,hg⟩⟩ := ZFC.inaccessible_level_small_l I C hw above reg strong ad rank
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rank x xv)
  obtain ⟨t,ht⟩ := ZF.exists_compositionInjection Z I hf hg
  have inc := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive μ md)
  obtain ⟨u,hu⟩ := inc
  refine ⟨ZF.exists_compositionInjection Z I ht hu,?_⟩
  intro iso
  obtain ⟨w,hw'⟩ := Structure.Equinumerous.symm Z I iso
  exact reg.isCardinal.2 μ md (ZF.equinumerous_of_cardinalLessOrEqual Z I ⟨u,hu⟩
    (ZF.exists_compositionInjection Z I hw'.1 ht))

include d in
theorem transitive (xt : M.mem x T) (tr : M.TransitiveSet x) :
    N.TransitiveSet (c x) := by
  intro y yx t ty
  obtain ⟨u,ux,rfl⟩ := (d.at_mem xt _).mp yx
  obtain ⟨v,vu,rfl⟩ := (d.at_mem (d.source _ xt _ ux) _).mp ty
  exact (d.at_mem xt _).mpr ⟨v,tr _ ux _ vu,rfl⟩

include d h sc vr rt
/-- The collapse fixes j''Vδ as an actual pointwise equation. No
induction on the external membership relation is used. -/
theorem fixed (xr : M.mem x R) : c x = j x := by
  obtain ⟨L,ll⟩ := KP.intersection_exists_d (ZF.modelsKP ZN) s (j R)
  have el : Elementary M N j := h.el
  have closed (u : M.Domain) (ur : M.mem u R) : Sub N (j u) L := by
    intro y yu
    obtain ⟨z,zu,rfl⟩ :=
      (h.full u (hereditary_small (C := C) sc vr ur) y).mp yu
    have zr := v_transitive_l I vr u ur z zu
    exact (ll _).mpr ⟨(h.image _).mpr ⟨z,d.source _ rt _ zr,rfl⟩,(el.mem _ _).mpr zr⟩
  have tr : N.TransitiveSet L := by
    intro y yl
    obtain ⟨ys,yr⟩ := (ll _).mp yl
    obtain ⟨u,_,rfl⟩ := (h.image _).mp ys
    exact closed u ((el.mem _ _).mp yr)
  exact (d.collapse.fixed ZN tr (fun t ht => ((ll _).mp ht).1)
    (closed _ xr) (d.graph _ (d.source _ rt _ xr))).symm

theorem moved (dt : M.mem δ T) : N.mem (c δ) (j δ) := by
  have el : Elementary M N j := h.el
  have card := (inaccessible C sc).1.isCardinal
  have ord := (el.regular (ZF.modelsKP Z) (ZF.modelsKP ZN) (inaccessible C sc).1).isCardinal.1
  have sub : Sub N (c δ) (j δ) := by
    intro y hy
    obtain ⟨x,xd,rfl⟩ := (d.at_mem dt _).mp hy
    rw [d.fixed h sc vr rt (ZF.v_ordinal_mem_l _ Z vr xd)]
    exact (el.mem _ _).mpr xd
  have co := ord.of_transitive_subset sub (d.transitive dt card.1.transitive)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZN) co ord with eq|lt|gt
  · have js : Sub N (j δ) s := by
      intro y hy
      rw [← eq] at hy
      obtain ⟨x,xd,rfl⟩ := (d.at_mem dt _).mp hy
      exact (h.image _).mpr ⟨x,d.source _ dt _ xd,
        (d.fixed h sc vr rt (ZF.v_ordinal_mem_l _ Z vr xd)).symm⟩
    exact (h.small.2 (ZF.equinumerous_of_cardinalLessOrEqual ZN J h.small.1
      (ZF.exists_inclusionInjection ZN J js))).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP ZN) _ (sub _ gt)).elim

end CutCopy
end UltimateL.CaptureModel
