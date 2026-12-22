import YesMetaZFC.SetTheory.Stationary.SingleTowerReals
import UltimateL_DirectedSealing

/-!
# Poveda §3.4 and §3.7 for the native countable tower

The tower presentation is not an assumed abstract elementary map.
For any actual generic of YesMetaZFC's countable tower over a Woodin
cardinal, we construct the check map, the elementary map into the raw
quotient and its collapse into V[J]. The real-space agreement is proved
for every such presentation. Large-cardinal hypotheses of external
sealing results remain separate from the Woodin bound used here.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J

/-- The two maps out of the ground are different. Here e is the
check-value map, j is the constant-class map and i is the collapse. -/
structure CountablePresentation where
  e : FullMap M D
  ground : ∀ x, Gval_d M P U P J x (e.map x)
  j : M.Domain → N.Domain
  image : ∀ x, Ft_image_d Z order g x (j x)
  i : FullMap N D
  copy : ∀ p, Ct_copy_d CM order g e.map p (i.map p)

variable (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I w V P)
local_alias "O" => ct_order_l Z carrier order
local_alias "CN" => ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g
local_alias "ZD" => preserves_zf_l O Z g

include hw wd rank carrier in
/-- Construct the complete presentation in the same extension V[J]. -/
theorem countable_presentation : Nonempty (CountablePresentation CM order g) := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨e,ck,ef,ei⟩ := check_map_l O Z g hb
  have gr x := (gval_check_map_l O Z g hb e ck x (e x)).mpr rfl
  obtain ⟨π,pi,pf,copies,_⟩ := ct_reals_l CM hw wd rank carrier order g e ei ef gr
  let j x := Classical.choose (ft_image_total_l Z order g x)
  exact ⟨⟨⟨e,ei,ef⟩,gr,j,fun x => Classical.choose_spec (ft_image_total_l Z order g x),
    ⟨π,pi,pf⟩,copies⟩⟩

variable (a : CountablePresentation CM order g)

include hw rank carrier in
/-- Łoś for the literal constant representatives of this tower. -/
theorem countable_elementary : Elementary a.j := by
  intro n φ closed ρ
  exact (ft_project_elementary_l CM hw rank (Ct_carrier_d.refines_l I carrier)
    order g φ closed ρ (image_env_l a.j ρ) (fun k => a.image (ρ.bound k))).symm

include hw wd rank in
/-- j(R) is the full real space of V[J] after the collapse. In contrast
e(R), the check value of the old reals, need not be that space. -/
theorem countable_reals {R : M.Domain} (real : Baire_d I w R) :
    Baire_d (kp_pair_l (ZF.modelsKP ZD)) (a.i.map (a.j w)) (a.i.map (a.j R)) := by
  obtain ⟨π,_,_,copies,u,_,ou,ue,_,_,X,Y,bx,byY,hxy⟩ :=
    ct_reals_l CM hw wd rank carrier order g a.e.map a.e.inj a.e.full a.ground
  have eq : a.i.map = π := funext fun p =>
    Ct_copy_d.unique_l CM order g a.e.map ZD (a.copy p) (copies p)
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  let ρ : Env M 2 := ⟨fun i => [w,R].get i,fun _ => w⟩
  let η := image_env_l a.j ρ
  let ZN := ZFC.models_zf_l CN
  have ob : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (a.j w) (a.j R) :=
    (baire_sat_l _ ZN.1 η (.bound 0) (.bound 1)).mp
      ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp
        ((baire_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr real))
  have uu := ob.1.eq_l ZN.1 ou
  have bb : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (a.j w) X := uu.symm ▸
    (show Baire_d (kp_pair_l (ZF.modelsKP ZN)) u X from ⟨ou,bx⟩)
  have ix := baire_unique_l _ ZN.1 ob bb
  rw [eq,ix,uu,ue,hxy]
  exact ⟨image_omega_kp_l a.e.map a.e.inj a.e.full Z (ZF.modelsKP ZD) hw,byY⟩

local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

/-- Maximality only at the target's own ω₁ and for the single code
`ubMatrix`. The cardinal exists in N; it need not be ω₁ of the ground. -/
def CountableMaximality : Prop :=
  ∀ κ, N.IsCardinalSuccessor IN κ (a.j w) → DirectedMaximality CN a.i.map κ

/-- The forward inclusion for an actual countable tower. No Steel
inclusion or matching collapse is used. The conclusion is *topological*;
there is no FMW assumption on the tower extension D. -/
theorem countable_forward
    (groundFMW : FMW Z) (fmw : GenericFMW.{u})
    (max : CountableMaximality CM order g hw rank carrier a)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    TopPhi (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) (a.i.map (a.j Γ)) := by
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real groundFMW).mp good
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real gamma
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique ZN IN
    (rn.1.isOrdinal (ZF.modelsKP ZN))
  obtain ⟨b,hb⟩ := args_exists ZN (a.j w) (a.j R) (a.j Γ)
  have bx := box_of_phi CN rn (Γ := a.j Γ) (fun A => (gn A).mp)
  have forced := matrix_box CN fmw hb rn bx
  have dir := directed_box CN rn.1 hκ.2.1 forced
  have sat := max κ hκ (a.i.map b) ⟨b,rfl⟩ ⟨b,rfl,dir⟩
  obtain ⟨p,hp,hb'⟩ := hb
  have args : Args (a.i.map b) (a.i.map (a.j w)) (a.i.map (a.j R)) (a.i.map (a.j Γ)) :=
    ⟨a.i.map p,image_kpair_l a.i.map a.i.full hp,image_kpair_l a.i.map a.i.full hb'⟩
  obtain ⟨u,X,Y,hs,h⟩ := (sat_ubMatrix ZD (a.i.map b)).mp sat
  obtain ⟨rfl,rfl,rfl⟩ := args_unique hs args
  exact h

/-- Steel's reverse inclusion in pointwise form for this actual
collapse. The hypothesis refers to the topological notion in V[J]. -/
def SteelInclusion (R Γ : M.Domain) : Prop :=
  ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
    UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      D.mem A (a.i.map (a.j Γ))

include wd in
/-- §3.4, countable-tower instance. The real agreement is a conclusion
alongside the equality expressed by the exact membership criterion. -/
theorem countable_sealing (groundFMW : FMW Z) (fmw : GenericFMW.{u})
    (max : CountableMaximality CM order g hw rank carrier a)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (steel : SteelInclusion CM order g a (w := w) R Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP ZD)) (a.i.map (a.j w)) (a.i.map (a.j R)) ∧
      TopGamma (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) (a.i.map (a.j Γ)) := by
  have forward := countable_forward CM order g hw rank carrier a groundFMW fmw max real good
  exact ⟨countable_reals CM order g hw wd rank carrier a real,
    fun A => ⟨forward A,fun h => steel A h.1 h.2⟩⟩

/-- A chosen presentation, derived from the actual tower and its
generic. Each of the maps has an accompanying defining relation. -/
noncomputable def actualTower (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (carrier : Ct_carrier_d I w V P) :
    CountablePresentation CM order g :=
  Classical.choice (countable_presentation CM order g hw wd rank carrier)

local_alias "T" => actualTower CM order g hw wd rank carrier

/-- Native countable tower version without any assumed embedding,
collapse, agreement on reals, or target-model axiom. -/
theorem actual_countable_sealing (groundFMW : FMW Z) (fmw : GenericFMW.{u})
    (max : CountableMaximality CM order g hw rank carrier T)
    {R Γ : M.Domain} (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (steel : SteelInclusion CM order g T (w := w) R Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP ZD)) (T.i.map (T.j w)) (T.i.map (T.j R)) ∧
      TopGamma (M := D) (T.i.map (T.j w)) (T.i.map (T.j R)) (T.i.map (T.j Γ)) :=
  countable_sealing CM order g hw wd rank carrier T groundFMW fmw max real good steel

end UltimateL.Sealing

