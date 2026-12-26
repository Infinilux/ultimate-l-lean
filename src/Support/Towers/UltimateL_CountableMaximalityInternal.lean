import UltimateL_NamedReduction
import UltimateL_SeedBox
import UltimateL_CountableSealing

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.Seed
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
    {ω δ V P R : D.Domain} {J : D.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "EJ" => extension_l D Z P R P J
variable (order : ∀ a b, Entry_d D a b R ↔ D.mem a P ∧ D.mem b P ∧ Ft_le_d (M:=D) a b)
    (gen : Generic_d D P R P J) (hw : D.IsOmega ω) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

include hw wd rank carrier

/-- A regular rank containing the range of the chosen representative gives
an actual bounded quotient in the forcing extension. Coherence of internal
countable-tower copies identifies its value with the supplied presentation.
No external well-foundedness or external ordinal comparison is needed. -/
theorem countable_chart_maximality_internal
    (enum : Nat → D.Domain) (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (f : Ft_rep_m I J) (κ : D.Domain) {φ : Matrix}
    (box : ∀ x b, Rd_entry_d (M:=D) x b f.graph → MatrixDirectedBox C φ κ b)
    (hκ : D.IsCardinalSuccessor I κ ω) :
    Maximality.Sat EJ φ (a.i.map (ft_class_l Z order gen f)) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  let t : Tower I .countable ω δ V P R :=
    ⟨hw,(inaccessible C sc).2.2,rank,carrier,order,ct_order_l Z carrier order,
      ⟨b,(gen.proper b hb).1⟩⟩
  obtain ⟨ω',hw',_,above'⟩ := sc.1
  have above : D.mem ω δ := hw'.eq_l Z.1 hw ▸ above'
  obtain ⟨reg,strong,_⟩ := inaccessible C sc
  obtainₛ S, read := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  obtainₛ s, hs := ⟪{δ, S}⟫
  obtain ⟨θ,X,regular,_,rX,sX⟩ := ZFC.v_regular_cover_l I C hw s
  have tr := v_transitive_l I rX
  have lt := ZF.v_ordinal_height_l Z rX reg.isCardinal.1 (tr _ sX _ ((hs δ).mpr (.inl rfl)))
  have SX := tr _ sX _ ((hs S).mpr (.inr rfl))
  have fn : D.IsSetFunctionFromTo I f.graph f.condition X :=
    ⟨f.function,f.domain,fun p hp => ((f.domain p).mp hp).imp fun x px =>
      ⟨tr S SX x ((read x).mpr ⟨p,px⟩),px⟩⟩
  have closed := Seed.closed_graphs C t above reg strong
    (regular.isCardinal.1.transitive.memberSubset lt) regular rX
  have bf := fn0_of_function_l (ZF.modelsKP Z) fn
  have br : Fe_bounded_d Z X f := ⟨closed _ _ (gen.proper _ f.generic).1 bf,bf⟩
  let F := ft_class_l Z order gen f
  obtain ⟨jX,img,hF⟩ := ft_representative_member_l Z order gen f fn
  obtain ⟨A,q,B,L,U,h,quot,iso,fwd,back⟩ :=
    ct_rank_collapse_l C hw wd rank carrier order gen a.e.map a.e.inj a.e.full a.ground
      lt regular rX img
  have trN := ct_image_transitive_l C hw rank carrier order gen tr img
  obtain ⟨u,_,col⟩ := fwd F hF
  have cu : Ct_copy_d C order gen a.e.map F u :=
    ⟨θ,X,jX,A,q,B,L,U,h,rX,img,trN,quot,iso,fun p hp => (fwd p hp).imp fun _ h => h.2,back,col⟩
  have zE := preserves_zf_l t.order Z gen
  have eq := Ct_copy_d.unique_l C order gen a.e.map zE cu (a.copy F)
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z t.order a.e.map a.ground
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  have chart := Seed.chart_of_quotient Z t.graph gen zE.1 a.e.inj a.e.full hH table zE quot iso br col
  have sat := countable_chart_maximality_of_cuts C enum onto (UnboundedInaccessibles.admits C high) sc t gen f.generic tr closed table
    a.e.map a.ground hH chart κ box ⟨(fun h => nomatch h), fun _ => hκ⟩
  exact eq ▸ sat

theorem countable_matrix_internal
    (enum : Nat → D.Domain) (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ)
    {l p : N.Domain} (succ : N.IsCardinalSuccessor IN l (a.j ω))
    {φ : Matrix} (box : MatrixDirectedBox CN φ l p) : Maximality.Sat EJ φ (a.i.map p) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  let t : Tower I .countable ω δ V P R :=
    ⟨hw,(inaccessible C sc).2.2,rank,carrier,order,ct_order_l Z carrier order,
      ⟨b,(gen.proper b hb).1⟩⟩
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨f,eq,ok⟩ := pointwise_box C t gen hκ (a.image ω) succ box
  rw [←eq]
  exact countable_chart_maximality_internal C order gen hw wd rank carrier a enum onto high sc f κ ok hκ

theorem countable_maximality_internal
    (enum : Nat → D.Domain) (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) : CountableMaximality C order gen hw rank carrier a := by
  rintro l succ _ _ ⟨p,rfl,box⟩
  exact countable_matrix_internal C order gen hw wd rank carrier a enum onto high sc (φ := ubMatrix) succ box

#print axioms countable_chart_maximality_internal
#print axioms countable_maximality_internal
end UltimateL.CoveringInternal

