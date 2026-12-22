import UltimateL_ChartArbitrary
import UltimateL_WoodinSupercompact

/-!
# Poveda 2.1 on arbitrary externally well-founded ground presentations

No enumeration of the ground is used. The extra inaccessible cuts are
obtained from unbounded Woodin cardinals in the intended application.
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

variable (wf : WellFounded D.mem) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ)
include wf high sc

section Both
variable (t : Tower I k ω δ V P R) (g : Generic_d D P R P J)
local_alias "N" => ft_structure_l Z t.graph g
local_alias "CN" => ft_models_zfc_l C t.omega t.rank t.carrier.refines t.graph g
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

theorem full_map_maximality_wf
    (i : FullMap N EJ) (f : Ft_rep_m I J)
    (κ : D.Domain) {φ : Matrix}
    (box : ∀ x b, Rd_entry_d (M:=D) x b f.graph → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat EJ φ (i.map (ft_class_l Z t.graph g f)) := by
  obtain ⟨X,tr,closed,e,inj,full,ground,_,_,_,_,_,_,quot,iso,br,coll⟩ :=
    chart_of_full_map C t g wf sc i f
  obtain ⟨H,hH,_⟩ := g.value_set_l Z t.order e ground
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  have zE := preserves_zf_l t.order Z g
  have ch := chart_of_quotient Z t.graph g zE.1 inj full hH table zE quot iso br coll
  exact chart_maximality_wf C wf high sc t g f.generic tr closed table
    e ground hH ch κ box level

theorem omega_one_wf (i : FullMap N EJ)
    {w l p : N.Domain} (img : Ft_image_d Z t.graph g ω w)
    (succ : N.IsCardinalSuccessor IN l w) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (i.map p) := by
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (t.omega.isOrdinal (ZF.modelsKP Z))
  obtain ⟨f,eq,ok⟩ := pointwise_box C t g hκ img succ box
  rw [←eq]
  exact full_map_maximality_wf C wf high sc t g i f κ ok
    ⟨fun _ => .inr hκ,fun _ => hκ⟩
end Both

variable (order : ∀ a b, Entry_d D a b R ↔ D.mem a P ∧ D.mem b P ∧ Ft_le_d (M:=D) a b)
    (gen : Generic_d D P R P J) (hw : D.IsOmega ω) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

theorem countable_matrix_wf {l p : N.Domain}
    (succ : N.IsCardinalSuccessor IN l (a.j ω)) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (a.i.map p) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  let t : Tower I .countable ω δ V P R :=
    ⟨hw,(inaccessible C sc).2.2,rank,carrier,order,ct_order_l Z carrier order,⟨b,(gen.proper b hb).1⟩⟩
  exact omega_one_wf C wf high sc t gen a.i (a.image ω) succ box

theorem countable_maximality_wf : CountableMaximality C order gen hw rank carrier a := by
  rintro l succ _ _ ⟨p,rfl,box⟩
  exact countable_matrix_wf C wf high sc order gen hw rank carrier a (φ := ubMatrix) succ box

omit wf in
theorem woodin_for_countable : Woodin_d I δ := by
  obtain ⟨_,_,card,_⟩ := sc.1
  obtain ⟨_,da,reg,st⟩ := high δ card.1
  obtain ⟨_,at',regT,stT⟩ := high _ reg.isCardinal.1
  exact SC.woodin_of_ranks (C := C) sc da reg st at' regT stT

local_alias "WD" => woodin_for_countable C high sc
local_alias "T" => actualTower C order gen hw WD rank carrier

/-- The countable tower is constructed, not supplied as a FullMap. -/
theorem actual_countable_matrix_wf {l p : N.Domain}
    (succ : N.IsCardinalSuccessor IN l (T.j ω)) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (T.i.map p) :=
  countable_matrix_wf C wf high sc order gen hw rank carrier T succ box

theorem actual_countable_forward_wf
    {X Γ : D.Domain} (real : Baire_d I ω X) (good : TopGamma (M:=D) ω X Γ) :
    TopPhi (M:=EJ) (T.i.map (T.j ω)) (T.i.map (T.j X)) (T.i.map (T.j Γ)) :=
  countable_forward C order gen hw rank carrier T
    (countable_maximality_wf C wf high sc order gen hw rank carrier T) real good

theorem actual_countable_sealing_wf
    {X Γ : D.Domain} (real : Baire_d I ω X) (good : TopGamma (M:=D) ω X Γ)
    (steel : SteelInclusion C order gen T (w:=ω) X Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (ct_order_l Z carrier order) Z gen)))
      (T.i.map (T.j ω)) (T.i.map (T.j X)) ∧
      TopGamma (M:=EJ) (T.i.map (T.j ω)) (T.i.map (T.j X)) (T.i.map (T.j Γ)) :=
  actual_countable_sealing C order gen hw WD rank carrier
    (countable_maximality_wf C wf high sc order gen hw rank carrier T) real good steel

end UltimateL.CoveringInternal
