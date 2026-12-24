import UltimateL_WoodinWilsonExactPair
import UltimateL_SteelMeasure
import UltimateL_SteelTransport

/-! The projection equality used in DMT 6.4 Case 1. The check map
and the collapse of the stationary embedding are distinct. A literal
map of their alphabets is constructed inside the forcing extension,
so projection agreement is proved even on newly added reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (g : Generic_d M P U P G) (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P) (a : CountablePresentation C order g)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P G
local_alias "O" => ct_order_l Z carrier order
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order g
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "ZE" => preserves_zf_l O Z g
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

include hw rank carrier in
private theorem steel_capture_elementary : UltimateL.CaptureModel.Elementary M N j := by
  have el : UltimateL.Sealing.Elementary j := countable_elementary C order g hw rank carrier a
  intro n φ cl ρ σ eq
  exact (Formula.closed_env_l φ cl (ρ := σ) (η := image_env_l j ρ) (funext eq)).trans
    (el φ cl ρ).symm

include hw wd rank carrier in
set_option maxHeartbeats 4500000 in
/-- For a genuine pair that is complementary on the ground and forced
to cover by this stationary tower, both signs agree on every real of
the tower extension. The same actual internal chart handles all
branches of both signs. No preservation of projections is a premise. -/
theorem gh_steel_ct_pair_projection_eq {R B κ Q F T S : M.Domain}
    (pair : GroundPair Z w R B κ Q F T S)
    (cover : Cr_force_cover_d (M:=M) P U w Q F T S) :
    let low := fun t x => Tp_projection_d IE (e w) (e w) (e Q) (e F) (e t) x
    let high := fun t x => Tp_projection_d IE (i (j w)) (i (j w)) (i (j Q)) (i (j F)) (i (j t)) x
    ∃ L, D.IsSetFunctionFromTo IE L (e Q) (i (j Q)) ∧
      (∀ p, M.mem p Q → Rd_entry_d (e p) (i (j p)) L) ∧
      ∀ x, (low T x ↔ high T x) ∧ (low S x ↔ high S x) := by
  intro low high
  have el : UltimateL.CaptureModel.Elementary M N j := steel_capture_elementary C order g hw rank carrier a
  obtain ⟨realN,prodN,wordsN,posN,negN,readsN⟩ := elementary_ground_pair Z ZN el pair
  obtain ⟨_,prod,words,_,_,_⟩ := pair
  obtain ⟨sameW,fix⟩ := copy_omega C order g hw wd rank carrier a
  obtain ⟨L,fn,reads⟩ := restriction C order g a hw wd rank carrier Q
  have chart := fn0_function_l (ZF.modelsKP ZE) fn
  have wordsE := image_fseq_l ZN ZE i a.i.inj a.i.full realN.1
    (image_omega_kp_l i a.i.inj a.i.full ZN (ZF.modelsKP ZE) realN.1) wordsN
  have pushes {t : M.Domain} {x : D.Domain} (h : low t x) : high t x :=
    later_projection_of_literal_chart Z ZN ZE a.e j el a.i hw prod words wordsE
      sameW.symm (fun n hn => (fix ⟨n,hn⟩).symm) chart reads h
  have disjoint := disjoint_in_outer CN ZE i a.i.inj a.i.full realN.1 prodN wordsN posN negN readsN
  have total := Cr_force_cover_d.truth_l C cover O g e a.ground
  have isReal {t : M.Domain} {x : D.Domain} (hit : high t x) : Fn0_d (e w) (e w) x := by
    obtain ⟨_,_,_,left⟩ := hit
    exact sameW ▸ fn0_of_function_l (ZF.modelsKP ZE) left.1
  refine ⟨L,chart,reads,fun x => ⟨⟨pushes,?_⟩,⟨pushes,?_⟩⟩⟩
  · intro ht
    exact (total x (isReal ht)).resolve_right (fun hs => disjoint x ht (pushes hs))
  · intro hs
    exact (total x (isReal hs)).resolve_left (fun ht => disjoint x (pushes ht) hs)

include hw wd rank carrier in
set_option maxHeartbeats 4500000 in
/-- The exact set parameter for Case 1: the new reals satisfying the
checked ground tree are precisely those in the collapsed image of
its projection. The negative sign has the actual relative complement,
not just nonmembership for old reals. -/
theorem gh_steel_ct_pair_parameter_read {R B κ Q F T S : M.Domain}
    (pair : GroundPair Z w R B κ Q F T S)
    (cover : Cr_force_cover_d (M:=M) P U w Q F T S) :
    ∀ x : D.Domain, Fn0_d (e w) (e w) x →
      (Tp_projection_d IE (e w) (e w) (e Q) (e F) (e T) x ↔ D.mem x (i (j B))) ∧
      (Tp_projection_d IE (e w) (e w) (e Q) (e F) (e S) x ↔ ¬ D.mem x (i (j B))) := by
  intro x xf
  have el : UltimateL.CaptureModel.Elementary M N j := steel_capture_elementary C order g hw rank carrier a
  obtain ⟨realN,prodN,wordsN,posN,negN,readsN⟩ := elementary_ground_pair Z ZN el pair
  obtain ⟨_,_,_,equal⟩ := gh_steel_ct_pair_projection_eq C order g hw wd rank carrier a pair cover
  have reals := countable_reals C order g hw wd rank carrier a pair.1
  have sameW := (copy_omega C order g hw wd rank carrier a).1
  have coded : D.IsSetFunctionFromTo IE x (i (j w)) (i (j w)) :=
    sameW.symm ▸ fn0_function_l (ZF.modelsKP ZE) xf
  obtain ⟨y,yr,rfl⟩ := (a.i.full (j R) x).mp ((reals.2 x).mpr coded)
  have yf := (realN.2 y).mp yr
  have imOmega := image_omega_kp_l i a.i.inj a.i.full ZN (ZF.modelsKP ZE) realN.1
  have reflect {t : N.Domain} (tree : Tree_d (j F) t) :
      Tp_projection_d IE (i (j w)) (i (j w)) (i (j Q)) (i (j F)) (i t) (i y) ↔
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j w) (j Q) (j F) t y :=
    ⟨tp_projection_reflect_l ZN ZE i a.i.inj a.i.full realN.1 imOmega
      (ZFC.dc_l (kp_pair_l (ZF.modelsKP ZN)) CN realN.1) prodN wordsN tree yf,
      Tp_projection_d.image_l ZN ZE i a.i.inj a.i.full prodN⟩
  have rn := readsN y (fn0_of_function_l (ZF.modelsKP ZN) yf)
  exact ⟨(equal (i y)).1.trans ((reflect posN).trans (rn.1.trans a.i.mem.symm)),
    (equal (i y)).2.trans ((reflect negN).trans (rn.2.trans (not_congr a.i.mem.symm)))⟩

#print axioms gh_steel_ct_pair_projection_eq
#print axioms gh_steel_ct_pair_parameter_read
end UltimateL.Intro.RankMarker
