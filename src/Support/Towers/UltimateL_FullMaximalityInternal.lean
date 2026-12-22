import UltimateL_NamedReduction
import UltimateL_SeedBox
import UltimateL_FullSealing

/-! The full-tower instance of the internal chart transfer belongs to the
bounded presentation used by Poveda §3.4, not to every bare full map. -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro UltimateL.Seed
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P R P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P)
    (a : FullPresentation CM order g hw rank carrier)
local_alias "N" => ft_structure_l Z order g
local_alias "E" => extension_l M Z P R P J
local_alias "CN" => ft_models_zfc_l CM hw rank (Ft_carrier_d.refines_l I carrier) order g
local_alias "BN" => rt_model_l (M := N) (a.j V) a.ne
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

/-- Recover the Π₂ transfer from the concrete full-tower quotient at
(V_δ) without any external well-foundedness of the ground structure. -/
theorem full_matrix_internal
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (high : UnboundedInaccessibles CM)
    (sc : SupercompactAt I δ) {φ : Matrix} {l : N.Domain}
    (succ : N.IsCardinalSuccessor IN l (a.j w))
    (b : BN.Domain) (box : MatrixDirectedBox CN φ l b.val) :
    Maximality.Sat E φ (a.i.map b) := by
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨ω,ow,_,above⟩ := sc.1
  have wd : M.mem w δ := ow.eq_l Z.1 hw ▸ above
  obtain ⟨reg,strong,lim⟩ := inaccessible CM sc
  let tower : Tower I .full w δ V P R :=
    ⟨hw,lim,rank,carrier,order,ft_order_l Z carrier order,⟨p,(g.proper p gp).1⟩⟩
  have closed := closed_graphs CM tower wd reg strong (fun _ h => h) reg rank
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨r,br,coll,ok⟩ := collapse_box CM tower g hκ (a.image w) succ box closed (a.copy b)
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false V P V
  obtain ⟨H,hH,_⟩ := g.value_set_l Z tower.order a.e.map a.ground
  have zE := preserves_zf_l tower.order Z g
  have chart := chart_of_quotient Z order g zE.1 a.e.inj a.e.full hH table zE a.quotient a.iso br coll
  exact countable_chart_maximality_of_cuts CM enum onto (UnboundedInaccessibles.admits CM high) sc tower g r.generic
    (v_transitive_l I rank) closed table a.e.map a.ground hH chart κ ok
    ⟨(fun _ => .inr hκ), (fun _ => hκ)⟩

theorem full_maximality_internal
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (high : UnboundedInaccessibles CM)
    (sc : SupercompactAt I δ) : FullMaximality CM order g hw rank carrier a := by
  intro l succ b box
  exact full_matrix_internal CM order g hw rank carrier a enum onto high sc (φ := ubMatrix) succ b box

#print axioms full_matrix_internal
#print axioms full_maximality_internal
end UltimateL.CoveringInternal

