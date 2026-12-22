import YesMetaZFC.SetTheory.Stationary.CountableRawLimit
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! # Actual Baire reals of a cofinal countable-tower quotient

A raw direct-limit real is represented in a literal bounded tower
stage. Reflect its real-function formula through the elementary
factor, after moving the representative to the specified cofinal
family. This is the tower side of Steel's 6.6 real alignment, not
the existence of the matching ordinary collapse generic. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C ω m W P R a U K η L ρ G)
local_alias "S" => Cr_stage_m Z ω η
local_alias "N" => cr_structure_l C h
local_alias "H" => ft_structure_l Z h.order h.generic
noncomputable abbrev cr_stage_structure (s : S) : Structure.{u} :=
  ft_structure_l Z s.order (h.low_generic_l C s)

private theorem actual_cr_stage_elementary (s : S) {n : Nat} (φ : Formula 1 n)
    (closed : φ.FreeClosed) (r : Env (cr_stage_structure C h s) n) :
    Formula.satisfies r φ ↔ Formula.satisfies (image_env_l (M := cr_stage_structure C h s) (N := N) (cr_stage_map_l C h s) r) φ := by
  let low := h.low_generic_l C s
  let map := cr_stage_map_l C h s
  let k := cr_to_high_l Z h.order h.generic ω η
  let f := ct_factor_l Z s.order low h.order h.generic
  let rN : Env N n := image_env_l map r
  let rH : Env H n := image_env_l f r
  have nEq i : rH.bound i = k (rN.bound i) := (cr_stage_high_l C h s (r.bound i)).symm
  have right := cr_project_elementary_l C h φ closed rN rH nEq
  have left := ct_factor_project_elementary_l C h.omega s.rank h.rank s.carrier h.carrier
    s.order low h.order h.generic φ closed r rH (fun _ => rfl)
  exact left.symm.trans right

private theorem actual_cr_stage_omega (s : S) {w : (cr_stage_structure C h s).Domain} (hw : (cr_stage_structure C h s).IsOmega w) :
    N.IsOmega (cr_stage_map_l C h s w) := by
  let r : Env (cr_stage_structure C h s) 1 := ⟨fun _ => w,fun _ => w⟩
  let q : Env N 1 := image_env_l (cr_stage_map_l C h s) r
  exact (Formula.satisfies_isOmega_iff q .newest).mp
    ((actual_cr_stage_elementary C h s (Formula.isOmega .newest) (Formula.isOmega_freeClosed _ rfl) r).mp
      ((Formula.satisfies_isOmega_iff r .newest).mpr hw))

private theorem actual_cr_stage_real (s : S) {w x : (cr_stage_structure C h s).Domain} :
    Fn0_d (M := cr_stage_structure C h s) w w x ↔ Fn0_d (M := N) (cr_stage_map_l C h s w) (cr_stage_map_l C h s w) (cr_stage_map_l C h s x) := by
  let zS := ZFC.models_zf_l (ft_models_zfc_l C h.omega s.rank (Ct_carrier_d.refines_l I s.carrier)
    s.order (h.low_generic_l C s))
  let zN := ZFC.models_zf_l (cr_models_zfc_l C h)
  let r : Env (cr_stage_structure C h s) 2 := ⟨fun i => [w,x].get i,fun _ => w⟩
  let q : Env N 2 := image_env_l (cr_stage_map_l C h s) r
  let φ : Formula 1 2 := fn0_m (.bound 0) (.bound 0) (.bound 1)
  have lo : Formula.satisfies r φ ↔ Fn0_d w w x :=
    fn0_sat_l zS.1 r (.bound 0) (.bound 0) (.bound 1)
  have hi : Formula.satisfies q φ ↔
      Fn0_d (M := N) (cr_stage_map_l C h s w) (cr_stage_map_l C h s w) (cr_stage_map_l C h s x) :=
    fn0_sat_l zN.1 q (.bound 0) (.bound 0) (.bound 1)
  exact lo.symm.trans ((actual_cr_stage_elementary C h s φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) r).trans hi)

/-- Every real of the actual raw cofinal countable-tower quotient is
the literal image of a real in any given cofinal family of its actual
bounded countable-tower quotients. No extra real coverage hypothesis
and no external well-foundedness is used. -/
theorem cofinal_countable_tower_baire_union {ι : Type v} (stages : ι → S)
    (cofinal : ∀ s : S, ∃ i, M.MemberSubset s.height (stages i).height)
    {Ω A : N.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l C h)))) Ω A)
    (x : N.Domain) :
    N.mem x A ↔ ∃ i,
      ∃ w B y : (cr_stage_structure C h (stages i)).Domain,
        Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l
          (ft_models_zfc_l C h.omega (stages i).rank (Ct_carrier_d.refines_l I (stages i).carrier)
            (stages i).order (h.low_generic_l C (stages i)))))) w B ∧
        (cr_stage_structure C h (stages i)).mem y B ∧
        cr_stage_map_l C h (stages i) w = Ω ∧ cr_stage_map_l C h (stages i) y = x := by
  let zN := ZFC.models_zf_l (cr_models_zfc_l C h)
  constructor
  · intro hx
    obtain ⟨s,y₀,yx⟩ := cr_stage_cover_l C h x
    obtain ⟨i,inc⟩ := cofinal s
    let t := stages i
    have sub : M.MemberSubset s.conditions t.conditions :=
      Ct_carrier_d.mono_l I s.carrier t.carrier (ZF.v_mono_l I Z s.rank t.rank inc)
    let y := ct_transition_l Z s.order (h.low_generic_l C s) t.order (h.low_generic_l C t) sub y₀
    have ey : cr_stage_map_l C h t y = x :=
      (cr_stage_transition_l C h s t sub y₀).trans yx
    let zT := ZFC.models_zf_l (ft_models_zfc_l C h.omega t.rank (Ct_carrier_d.refines_l I t.carrier)
      t.order (h.low_generic_l C t))
    obtain ⟨w,hw⟩ := ZF.exists_omega zT
    obtain ⟨B,ba⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP zT)) zT hw
    have ew : cr_stage_map_l C h t w = Ω :=
      (actual_cr_stage_omega C h t hw).eq_l zN.1 real.1
    have realx := fn0_of_function_l (ZF.modelsKP zN) ((real.2 x).mp hx)
    have realy : Fn0_d (M := cr_stage_structure C h t) w w y := (actual_cr_stage_real C h t).mpr (ew.symm ▸ ey.symm ▸ realx)
    exact ⟨i,w,B,y,ba,(ba.2 y).mpr (fn0_function_l (ZF.modelsKP zT) realy),ew,ey⟩
  · rintro ⟨i,w,B,y,ba,hy,ew,ey⟩
    let t := stages i
    let zT := ZFC.models_zf_l (ft_models_zfc_l C h.omega t.rank (Ct_carrier_d.refines_l I t.carrier)
      t.order (h.low_generic_l C t))
    have realy := fn0_of_function_l (ZF.modelsKP zT) ((ba.2 y).mp hy)
    have realx : Fn0_d (M := N) Ω Ω x := ew ▸ ey ▸ ((actual_cr_stage_real C h t).mp realy)
    exact (real.2 x).mpr (fn0_function_l (ZF.modelsKP zN) realx)

#print axioms cofinal_countable_tower_baire_union
end UltimateL.Intro.WeakCollapse
