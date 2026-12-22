import UltimateL_BoxConflict
import UltimateL_SeedTable
import UltimateL_PrelimGraphSeed
import UltimateL_CountableLabels

/-!
# Evaluating a named representative at the projected seed

If the collapsed name is the value of the local Mostowski collapse
of f̄, then its image in V[K] equals the ground copy of an actual value
of f. This is the uncollapsed parameter required by the directed box.
-/
namespace UltimateL.CoveringInternal.Start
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
  {C : D.Models ZFC} (s : Start C a P R K)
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
  (wf : WellFounded D.mem)
local notation "n" => ZF.modelsKP (models_of_elementary s.z.pe
  (rt_model_ext_l (And.left (ZFC.models_zf_l C))
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (Parameters.RankData.middleRank (Parameters.Data.toRankData A))) s.z.na)
  (ZFC.models_zf_l s.z.c))

include A sc wf

/-- The factor isomorphism on the image of a single transitive object.
The label and height construction can still use the ambient hypothesis;
the readback is separate from taking an external collapse. -/
theorem factor_iso {X : (Mc).Domain}
    {p : (F).Domain} (img : Ft_image_d Zc s.z.tower.graph s.z.g X p) :
    Seed.IsoBelow F Vθ p (s.z.j X) (Seed.factor s.z.pe n Zc s.z.tower.graph s.z.g) := by
  have strong := (inaccessible C sc).2.1
  have reg := (local_limit C s.z.nb s.z.na s.z.pe s.z.c A.toRankData s.z.cut strong).1
  have std := (std_omega_acc_iff_l (ZF.modelsKP Zg) A.towerData.omega).mp (wf.apply _)
  have alt := s.z.h.alternatives C s.z.nb s.z.na s.z.pe s.z.graph s.z.range
    s.z.c wf A strong s.side s.gen s.z.cut s.z.tower s.z.full
    (fun cnt => Seed.coded_of_label C s.z.na s.z.pe n s.z.range s.side s.gen
      s.z.cut std A strong (MeasureStep.can_label C A sc wf cnt))
  have wfθ : WellFounded (Vθ).mem := InvImage.wf Subtype.val wf
  rcases alt with ⟨carrier,⟨h⟩,cover⟩ | ⟨carrier,code⟩
  · exact Seed.full_iso s.z.pe n s.z.c s.z.tower.omega reg.isLimitOrdinal s.z.tower.rank
      carrier s.z.tower.graph s.z.g wfθ h reg.isCardinal img (fun x _ => cover x)
  · exact Seed.countable_iso s.z.pe n s.z.c s.z.tower.omega reg.isLimitOrdinal
      s.z.tower.rank carrier s.z.tower.graph s.z.g img (fun x _ => code x)

/-- The restriction of the raw factor to the image of *any* transitive X,
not only the particular rank at which names are eventually evaluated. -/
theorem collapse_fiber {X : (Mc).Domain} (tr : (Mc).TransitiveSet X)
    {p : (F).Domain} (img : Ft_image_d Zc s.z.tower.graph s.z.g X p) :
    Seed.Collapsed F Vθ p (s.z.j X) (Seed.factor s.z.pe n Zc s.z.tower.graph s.z.g) := by
  exact Seed.IsoBelow.collapse (s.factor_iso A sc wf img)
    (Seed.transitive_map s.z.pe tr) (n).1 (InvImage.wf Subtype.val wf)

omit sc wf in
/-- §2.17 readback in the actual common extension. A set-sized factor
isomorphism on the image of X suffices. The inverse graph already stored
in the alignment identifies the value of the chart; no externally
well-founded collapse of the whole bounded quotient is needed here. -/
theorem read_chart_of_factor_iso (X T : (Mc).Domain)
    (tr : D.TransitiveSet (s.z.j X).val)
    (closed : ∀ p f, D.mem p a.tower → Fn0_d p (s.z.j X).val f → D.mem f (s.z.j X).val)
    {Y D' : D.Domain}
    (table : Fe_table_d false (s.z.j X).val a.tower (s.z.j X).val Y D' (s.z.j T).val)
    {e : (Mc).Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ z, (Mc).mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d Mc s.z.p s.z.r s.z.p G x (e x))
    {H B C₀ q U k u : (E).Domain}
    (hH : ∀ y, (E).mem y H ↔ ∃ b, G b ∧ e b = y)
    (chart : Chart (e X) H (e T) (e s.f) B C₀ q U k u)
    {p : (F).Domain} (img : Ft_image_d Zc s.z.tower.graph s.z.g X p)
    (iso : Seed.IsoBelow F Vθ p (s.z.j X) (Seed.factor s.z.pe n Zc s.z.tower.graph s.z.g)) :
    ∃ t b, Rd_entry_d (M := D) t b a.f ∧ s.z.m u = s.z.e b := by
  have tr' := v_transitive_l Ig A.middleRank
  have zθ := models_of_elementary s.z.pe (rt_model_ext_l Zg.1 tr' s.z.na) Zc
  rw [← s.z.jp] at closed table
  have closed' := Seed.pull_closed Zg tr' s.z.na zθ s.z.pe Zc
    (P := s.z.p) (X := X) closed
  have zE := preserves_zf_l s.z.tower.order Zc s.z.g
  have w := preserves_zf_l (s.side.cond_order C) Zg s.gen
  have selects := Seed.pull_selected Zg tr' s.z.na zθ s.z.pe Zc
    (X := X) (T := T) s.z.g table zE.1 inj full hH
  have fi (x : (Vθ).Domain) y :
      D.mem y x.val ↔ ∃ t : (Vθ).Domain, (Vθ).mem t x ∧ t.val = y :=
    ⟨fun h => ⟨⟨y, tr' _ x.property _ h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  have fi' := image_full_comp_l (M := Vθ) (N := D) («F» := W) Subtype.val s.z.e fi s.z.h.full
  have ii : Function.Injective (fun x : (Vθ).Domain => s.z.e x.val) :=
    fun _ _ eq => Subtype.ext (s.z.h.inj eq)
  have graph (x : (Mc).Domain) y :
      Rd_entry_d (s.z.m (e x)) y s.z.σ ↔ y = s.z.e (s.z.j x).val := by
    rw [s.z.fixesM x (e x) (ground x)]
    exact ⟨fun h => s.z.h.collapse.inverse_eq h (s.z.graph x),
      fun h => h.symm ▸ s.z.graph x⟩
  obtain ⟨r, eq, same⟩ := Seed.graph_chart_agrees w ii fi' s.z.pe n Zc s.z.tower.graph
    s.z.g zE inj full hH s.z.injM s.z.fullM selects chart img
    (fun r fn => closed' _ _ (s.z.g.proper _ r.generic).1 (fn0_of_function_l (ZF.modelsKP Zc) fn))
    iso (Seed.transitive_map s.z.pe (Seed.pull_transitive s.z.na s.z.pe tr)) graph
  obtain ⟨t, _, edge⟩ := Seed.value_spec s.z.pe (ZF.modelsKP Zc) n r
  refine ⟨t.val, (Seed.value s.z.pe (ZF.modelsKP Zc) n r).val, ?_, same⟩
  rw [eq] at edge
  rw [← s.jf]
  exact (rt_entry_l tr' s.z.na Zg.1 _ _ _).mp edge

#print axioms read_chart_of_factor_iso

end UltimateL.CoveringInternal.Start
