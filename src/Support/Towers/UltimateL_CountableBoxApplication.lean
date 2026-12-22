import UltimateL_FullMapMaximality

/-!
# The ω₁ instance of Poveda 2.1 and its countable-tower application

For either tower and any member of its raw ultrapower the externally
provided full map suffices; below, for the genuine countable tower, even
this map is constructed. Neither a pointwise forcing assumption nor
a bound on the parameter is a premise.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.Seed
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
    {k : Kind} {ω δ V P R : D.Domain} {J : D.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "EJ" => extension_l D Z P R P J

variable (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ)
include wf onto high sc

section BothTowers
variable (t : Tower I k ω δ V P R) (g : Generic_d D P R P J)
local_alias "N" => ft_structure_l Z t.graph g
local_alias "CN" => ft_models_zfc_l C t.omega t.rank t.carrier.refines t.graph g
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

theorem omega_one_with_inaccessibles (i : FullMap N EJ)
    {w l p : N.Domain} (img : Ft_image_d Z t.graph g ω w)
    (succ : N.IsCardinalSuccessor IN l w) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (i.map p) := by
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (t.omega.isOrdinal (ZF.modelsKP Z))
  obtain ⟨f,eq,ok⟩ := pointwise_box C t g hκ img succ box
  rw [←eq]
  exact full_map_maximality_with_inaccessibles C wf enum onto high sc t g i f κ ok
    ⟨fun _ => .inr hκ,fun _ => hκ⟩

end BothTowers

variable (order : ∀ a b, Entry_d D a b R ↔ D.mem a P ∧ D.mem b P ∧ Ft_le_d (M:=D) a b)
    (gen : Generic_d D P R P J) (hw : D.IsOmega ω) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

theorem countable_matrix_with_inaccessibles {l p : N.Domain}
    (succ : N.IsCardinalSuccessor IN l (a.j ω)) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (a.i.map p) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  let t : Tower I .countable ω δ V P R :=
    ⟨hw,(inaccessible C sc).2.2,rank,carrier,order,ct_order_l Z carrier order,⟨b,(gen.proper b hb).1⟩⟩
  exact omega_one_with_inaccessibles C wf enum onto high sc t gen a.i (a.image ω) succ box

theorem countable_maximality_with_inaccessibles :
    CountableMaximality C order gen hw rank carrier a := by
  rintro l succ _ _ ⟨p,rfl,box⟩
  exact countable_matrix_with_inaccessibles C wf enum onto high sc order gen hw rank carrier a
    (φ := ubMatrix) succ box

section ActualTower
variable (wd : Woodin_d I δ)
local_alias "T" => actualTower C order gen hw wd rank carrier

/-- For the actual countable tower the input to §3 is discharged. -/
theorem actual_countable_maximality :
    CountableMaximality C order gen hw rank carrier T :=
  countable_maximality_with_inaccessibles C wf enum onto high sc order gen hw rank carrier T

theorem actual_countable_forward
    {X Γ : D.Domain} (real : Baire_d I ω X) (good : TopGamma (M:=D) ω X Γ) :
    TopPhi (M:=EJ) (T.i.map (T.j ω)) (T.i.map (T.j X)) (T.i.map (T.j Γ)) :=
  countable_forward C order gen hw rank carrier T
    (actual_countable_maximality C wf enum onto high sc order gen hw rank carrier wd) real good

/-- The reverse (Steel) inclusion remains a separate input. -/
theorem actual_countable_sealing_of_steel
    {X Γ : D.Domain} (real : Baire_d I ω X) (good : TopGamma (M:=D) ω X Γ)
    (steel : SteelInclusion C order gen T (w:=ω) X Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (ct_order_l Z carrier order) Z gen)))
      (T.i.map (T.j ω)) (T.i.map (T.j X)) ∧
      TopGamma (M:=EJ) (T.i.map (T.j ω)) (T.i.map (T.j X)) (T.i.map (T.j Γ)) :=
  actual_countable_sealing C order gen hw wd rank carrier
    (actual_countable_maximality C wf enum onto high sc order gen hw rank carrier wd) real good steel
end ActualTower

end UltimateL.CoveringInternal
