import UltimateL_NamedDescent
import UltimateL_NamedDecode
import UltimateL_PrelimNamedUpsilon
import UltimateL_PrelimNamedLabels

/-! # Reading a parameter in arbitrary (possibly nonstandard) models

The inverse-collapse graph computes the factor on every bounded
representative. All uses of Foundation are internal to the model. -/
namespace UltimateL.CoveringInternal.NamedStart
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing

universe u
variable {D : Structure.{u}} {a : Parameters D}
  {P R κ b : D.Domain} {K : D.Domain → Prop}
  {C : D.Models ZFC} (s : NamedStart C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.z.c))
local notation "W" => extension_l D (ZFC.models_zf_l C) P R P K
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)
local notation "F" => ft_structure_l (ZFC.models_zf_l s.z.c) (Tower.graph s.z.tower) s.z.g
variable (A : a.Data (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.delta)

local notation "n" => ZF.modelsKP (models_of_elementary s.z.pe
  (rt_model_ext_l (And.left (ZFC.models_zf_l C))
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (Parameters.RankData.middleRank (Parameters.Data.toRankData A))) s.z.na)
  (ZFC.models_zf_l s.z.c))


include A sc

/-- The branch witnesses for the actual induced tower are constructed
from the named upper order. The full tower uses the internally covered
small sets; the countable tower uses the internal measurable-stage
labels. Neither branch needs external well-foundedness or standard ω. -/
theorem actual_graph_alternatives :
    Seed.GraphAlternatives (j := s.z.j) n s.z.c
      (Subtype.val : (Mc).Domain → (W).Domain)
      (fun x : (Vθ).Domain => s.z.e x.val) s.z.ω s.z.δ s.z.v s.z.p := by
  have strong := (inaccessible C sc).2.1
  exact s.z.h.graph_alternatives C s.z.nb s.z.na s.z.pe s.z.graph s.z.range s.z.c
    A strong s.side s.gen s.z.cut s.z.tower s.z.full
    (fun eq => Seed.named_coded_of_label C s.z.na s.z.pe n s.z.range s.side s.gen s.z.cut
      A (fun _ _ hx xp => lemma_2_12_internal C A strong s.side hx xp)
      (MeasureStep.internal_can_label C A sc s.side eq))

theorem iso_fiber {X : (Mc).Domain}
    {p : (F).Domain} (img : Ft_image_d Zc s.z.tower.graph s.z.g X p) :
    Seed.IsoBelow F Vθ p (s.z.j X) (Seed.factor s.z.pe n Zc s.z.tower.graph s.z.g) := by
  have strong := (inaccessible C sc).2.1
  have reg := (local_limit C s.z.nb s.z.na s.z.pe s.z.c A.toRankData s.z.cut strong).1
  rcases s.actual_graph_alternatives A sc with ⟨carrier,height,cover⟩ | ⟨carrier,code⟩
  · have zw := preserves_zf_l s.side.order Zg s.gen
    let ι : (Vθ).Domain → (W).Domain := fun x => s.z.e x.val
    have ii : Function.Injective ι := fun _ _ he => Subtype.ext (s.z.h.inj he)
    have fi := image_full_comp_l (M:=Vθ) Subtype.val s.z.e (s.target_full A.toRankData) s.z.h.full
    have fl (x : (Mc).Domain) y :
        (W).mem y x.val ↔ ∃ t : (Mc).Domain, (Mc).mem t x ∧ t.val = y :=
      ⟨fun a => ⟨⟨y,s.z.h.collapse.transitive _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
    have graph (x : (Mc).Domain) (y) : Rd_entry_d x.val y s.z.σ ↔ y = ι (s.z.j x) :=
      ⟨fun h => s.z.h.collapse.inverse_eq h (s.z.graph x),fun h => h.symm ▸ s.z.graph x⟩
    exact Seed.graph_full_iso s.z.pe n zw (fun _ _ he => Subtype.ext he) fl ii fi graph
      s.z.c s.z.tower.omega reg.isLimitOrdinal s.z.tower.rank carrier s.z.tower.graph s.z.g
      height reg.isCardinal img (fun x _ => cover x)
  · exact Seed.countable_iso s.z.pe n s.z.c s.z.tower.omega reg.isLimitOrdinal
      s.z.tower.rank carrier s.z.tower.graph s.z.g img (fun x _ => code x)

/-- A local value read from the chart gives a genuine edge of the
original representative, with the required equality in V[K]. -/
theorem read_chart_of_branches (X T : (Mc).Domain)
    (tr : D.TransitiveSet (s.z.j X).val)
    (closed : ∀ p f, D.mem p a.tower → Fn0_d p (s.z.j X).val f → D.mem f (s.z.j X).val)
    {Y D' : D.Domain}
    (table : Fe_table_d false (s.z.j X).val a.tower (s.z.j X).val Y D' (s.z.j T).val)
    {e : (Mc).Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ z, (Mc).mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d Mc s.z.p s.z.r s.z.p G x (e x))
    {H B C₀ q U k u : (E).Domain}
    (hH : ∀ y, (E).mem y H ↔ ∃ b, G b ∧ e b = y)
    (chart : Chart (e X) H (e T) (e s.f) B C₀ q U k u) :
    ∃ t b, Rd_entry_d (M := D) t b a.f ∧ s.z.m u = s.z.e b := by
  obtain ⟨p,img⟩ := ft_image_total_l Zc s.z.tower.graph s.z.g X
  have iso := s.iso_fiber A sc img
  have tr' := v_transitive_l Ig A.middleRank
  have zθ := models_of_elementary s.z.pe (rt_model_ext_l Zg.1 tr' s.z.na) Zc
  rw [← s.z.jp] at closed table
  have closed' := Seed.pull_closed Zg tr' s.z.na zθ s.z.pe Zc
    (P := s.z.p) (X := X) closed
  have selects := Seed.pull_selected Zg tr' s.z.na zθ s.z.pe Zc
    (X := X) (T := T) s.z.g table (preserves_zf_l s.z.tower.order Zc s.z.g).1 inj full hH
  have fi (x : (Vθ).Domain) y :
      D.mem y x.val ↔ ∃ t : (Vθ).Domain, (Vθ).mem t x ∧ t.val = y :=
    ⟨fun h => ⟨⟨y,tr' _ x.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have fi' := image_full_comp_l (M := Vθ) (N := D) («F» := W) Subtype.val s.z.e fi s.z.h.full

  let ι : (Vθ).Domain → (W).Domain := fun x => s.z.e x.val
  have ii : Function.Injective ι := fun _ _ he => Subtype.ext (s.z.h.inj he)
  have graph (x y) : Rd_entry_d (s.z.m (e x)) y s.z.σ ↔ y = ι (s.z.j x) := by
    rw [s.z.fixesM x _ (ground x)]
    exact ⟨fun h => s.z.h.collapse.inverse_eq h (s.z.graph x),fun h => h.symm ▸ s.z.graph x⟩
  obtain ⟨r,eq,val⟩ := Seed.graph_chart_agrees (preserves_zf_l s.side.order Zg s.gen)
    ii fi' s.z.pe n Zc s.z.tower.graph s.z.g
    (preserves_zf_l s.z.tower.order Zc s.z.g) inj full hH s.z.injM s.z.fullM selects chart img
    (fun r fn => closed' _ _ (s.z.g.proper _ r.generic).1
      (fn0_of_function_l (ZF.modelsKP Zc) fn)) iso
    (Seed.transitive_map s.z.pe (Seed.pull_transitive s.z.na s.z.pe tr)) graph
  obtain ⟨t,_,edge⟩ := Seed.value_spec s.z.pe (ZF.modelsKP Zc) n r
  refine ⟨t.val,(Seed.value s.z.pe (ZF.modelsKP Zc) n r).val,?_,val⟩
  rw [eq] at edge
  rw [← s.jf]
  exact (rt_entry_l tr' s.z.na Zg.1 _ _ _).mp edge

#print axioms actual_graph_alternatives
#print axioms iso_fiber
#print axioms read_chart_of_branches

end UltimateL.CoveringInternal.NamedStart
