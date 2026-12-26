import UltimateL_WoodinWilsonExactPair
import UltimateL_SteelMeasure
import UltimateL_SteelTransport
import UltimateL_WoodinDerivedHCFirstRead
import UltimateL_Intro_NestedJensen

/-! The projection equality used in DMT 6.4 Case 1. The check map
and the collapse of the stationary embedding are distinct. A literal
map of their alphabets is constructed inside the forcing extension,
so projection agreement is proved even on newly added reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse UltimateL.Intro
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

/-- The first-witness query fields, with all original parameters of the
defining matrix kept in their original order after the witness data. -/
def ghSteelFirstEnv {L : Structure.{u}} {n : Nat} (ρ : Env L n) (A R w S : L.Domain) :
    Env L (n+4) :=
  (((ρ.push S).push w).push R).push A

include hw wd rank carrier in
set_option maxHeartbeats 3500000 in
/-- Stationary correctness of the actual first-witness definition
(DMT 6.4 Case 1), on the exact copy of the real space. No specified
least stage, witness, or bound on the height is an input. -/
theorem gh_steel_ct_first_read_correct {R : M.Domain}
    (real : Baire_d I w R) {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n)
    (ρ : Env N n) (A S : N.Domain) :
    Formula.satisfies (ghSteelFirstEnv ρ A (j R) (j w) S) (hcFirstRead_m φ ψ) ↔
      Formula.satisfies (ghSteelFirstEnv (image_env_l i ρ) (i A) (i (j R)) (i (j w)) (i S))
        (hcFirstRead_m φ ψ) := by
  let v : Env M 2 := ⟨fun t => [w,R].get t,fun _ => w⟩
  have el : UltimateL.Sealing.Elementary j := countable_elementary C order g hw rank carrier a
  have realsN : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j R) :=
    (baire_sat_l _ ZN.1 (image_env_l j v) (.bound 0) (.bound 1)).mp
      ((el _ (baire_m_freeClosed _ _ rfl rfl) v).mp
        ((baire_sat_l I Z.1 v (.bound 0) (.bound 1)).mpr real))
  have realsE := countable_reals C order g hw wd rank carrier a real
  have ords α (oa : D.IsOrdinal α) : ∃ β, N.IsOrdinal β ∧ i β = α :=
    ct_ordinals_l C hw wd rank carrier order g e a.e.inj a.e.full a.ground
      i a.i.inj a.i.full a.copy oa
  have moved := hc_first_read_full_same_reals_ordinals ZN ZE a.i φ ψ
    (ghSteelFirstEnv ρ A (j R) (j w) S) realsN realsE
    (ZFC.dc_l (kp_pair_l (ZF.modelsKP ZN)) CN realsN.1) ords
  simpa only [ghSteelFirstEnv,image_env_push_l] using moved

include hw wd rank carrier in
set_option maxHeartbeats 4200000 in
/-- Case 1's two tree parameters and its first-witness query agree in
the same tower extension. The relative seed is constructed from the
actual second predicate and all reals. Both predicates are the exact
projections of the original checked trees, not names agreeing only
on the old reals. This is stationary correctness; it is not the
separate generic-absoluteness premise of tree production. -/
theorem gh_steel_ct_case1_stationary_read {R A B κ₁ Q₁ F₁ T₁ S₁ κ₂ Q₂ F₂ T₂ S₂ : M.Domain}
    (pair₁ : GroundPair Z w R A κ₁ Q₁ F₁ T₁ S₁)
    (cover₁ : Cr_force_cover_d (M:=M) P U w Q₁ F₁ T₁ S₁)
    (pair₂ : GroundPair Z w R B κ₂ Q₂ F₂ T₂ S₂)
    (cover₂ : Cr_force_cover_d (M:=M) P U w Q₂ F₂ T₂ S₂) :
    ∃ S : N.Domain, Seed (M:=N) (j B) (j R) S ∧ Seed (M:=D) (i (j B)) (i (j R)) (i S) ∧
      (∀ x : D.Domain, Fn0_d (e w) (e w) x →
        (Tp_projection_d IE (e w) (e w) (e Q₁) (e F₁) (e T₁) x ↔ D.mem x (i (j A))) ∧
        (Tp_projection_d IE (e w) (e w) (e Q₂) (e F₂) (e T₂) x ↔ D.mem x (i (j B)))) ∧
      ∀ {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env N n),
        Formula.satisfies (ghSteelFirstEnv ρ (j A) (j R) (j w) S) (hcFirstRead_m φ ψ) ↔
          Formula.satisfies (ghSteelFirstEnv (image_env_l i ρ) (i (j A)) (i (j R)) (i (j w)) (i S))
            (hcFirstRead_m φ ψ) := by
  obtain ⟨S,seed⟩ := seed_exists ZN (j B) (j R)
  have inner : Im_d i := ⟨a.i.inj,a.i.full,fun x hx =>
    (ct_ordinals_l C hw wd rank carrier order g e a.e.inj a.e.full a.ground
      i a.i.inj a.i.full a.copy hx).imp fun _ h => h.2⟩
  refine ⟨S,seed,seed.image ZE ZN inner,?_,fun φ ψ ρ =>
    gh_steel_ct_first_read_correct C order g hw wd rank carrier a pair₁.1 φ ψ ρ (j A) S⟩
  intro x xf
  exact ⟨(gh_steel_ct_pair_parameter_read C order g hw wd rank carrier a pair₁ cover₁ x xf).1,
    (gh_steel_ct_pair_parameter_read C order g hw wd rank carrier a pair₂ cover₂ x xf).1⟩

#print axioms gh_steel_ct_first_read_correct
#print axioms gh_steel_ct_case1_stationary_read

#print axioms gh_steel_ct_pair_projection_eq
#print axioms gh_steel_ct_pair_parameter_read
end UltimateL.Intro.RankMarker
