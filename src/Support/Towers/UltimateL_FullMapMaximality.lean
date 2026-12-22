import UltimateL_QuotientMaximality
import UltimateL_SeedBox
import UltimateL_CountableSealing
import YesMetaZFC.SetTheory.CumulativeRegularCover

/-!
# An arbitrary parameter in the transitive generic ultrapower

The extra high inaccessible cuts and the externally countable well-founded
ground are explicit. The parameter need not belong to the image of j(Vδ).
Choose a regular window *after* choosing its representative, and compare
the internal collapse of this window with the supplied full map.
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

variable (tower : Tower I k ω δ V P R) (gen : Generic_d D P R P J)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l C tower.omega tower.rank tower.carrier.refines tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

include tower gen in
theorem chart_of_full_map (wf : WellFounded D.mem)
    (sc : SupercompactAt I δ) (i : FullMap N EJ) (f : Ft_rep_m I J) :
    ∃ X, D.TransitiveSet X ∧ (∀ p r, D.mem p P → Fn0_d p X r → D.mem r X) ∧
    ∃ e : D.Domain → EJ.Domain, Function.Injective e ∧
      (∀ x y, EJ.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y) ∧
      (∀ x, Gval_d D P R P J x (e x)) ∧
      ∃ A q B L U r : EJ.Domain, Fe_quotient_d Z (G:=J) e X A q B L ∧ Wc_iso_d B L U r ∧
        Fe_bounded_d Z X f ∧ Fe_collapse_d Z tower.graph gen e X q r
          (ft_class_l Z tower.graph gen f) (i.map (ft_class_l Z tower.graph gen f)) := by
  obtain ⟨ω',hw',_,wd'⟩ := sc.1
  have above : D.mem ω δ := hw'.eq_l Z.1 tower.omega ▸ wd'
  obtain ⟨reg,strong,_⟩ := inaccessible C sc
  obtainₛ S, read := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  obtainₛ s, hs := ⟪{δ, S}⟫
  obtain ⟨θ,X,regular,_,rX,sX⟩ := ZFC.v_regular_cover_l I C tower.omega s
  have tr := v_transitive_l I rX
  have lt := ZF.v_ordinal_height_l Z rX reg.isCardinal.1 (tr _ sX _ ((hs δ).mpr (.inl rfl)))
  have ax := tr _ sX _ ((hs S).mpr (.inr rfl))
  have fn : D.IsSetFunctionFromTo I f.graph f.condition X :=
    ⟨f.function,f.domain,fun t ht => ((f.domain t).mp ht).imp fun x tx =>
      ⟨tr _ ax x ((read x).mpr ⟨t,tx⟩),tx⟩⟩
  have closed := closed_graphs C tower above reg strong
    (regular.isCardinal.1.transitive.memberSubset lt) regular rX
  have br : Fe_bounded_d Z X f := ⟨closed _ _ (gen.proper _ f.generic).1
    (fn0_of_function_l (ZF.modelsKP Z) fn), fn0_of_function_l (ZF.modelsKP Z) fn⟩
  obtain ⟨p,img,mem⟩ := ft_representative_member_l Z tower.graph gen f fn
  have trN : N.TransitiveSet p := by
    let ρ : Env D 1 := ⟨fun _ => X,fun _ => X⟩
    let η : Env N 1 := ⟨fun _ => p,fun _ => p⟩
    exact (transitive_sat_l η .newest).mp
      ((ft_project_elementary_l C tower.omega tower.rank tower.carrier.refines
        tower.graph gen _ (transitive_m_freeClosed .newest rfl) ρ η (fun _ => img)).mpr
          ((transitive_sat_l ρ .newest).mpr tr))
  have trE : EJ.TransitiveSet (i.map p) := by
    intro a ha b hb
    obtain ⟨s,sp,rfl⟩ := (i.full _ _).mp ha
    obtain ⟨t,ts,rfl⟩ := (i.full _ _).mp hb
    exact i.mem.mpr (trN _ sp _ ts)
  have iso : IsoBelow N EJ p (i.map p) i.map :=
    ⟨i.inj,fun _ _ => i.mem.symm,rfl,fun _ => (i.full _ _).mp⟩
  have zE := preserves_zf_l tower.order Z gen
  have col := iso.collapse trE zE.1 (RankTransfer.extension_wf Z tower.order gen wf)
  obtain ⟨e,checks,full,inj⟩ := check_map_l tower.order Z gen f.generic
  have ground x : Gval_d D P R P J x (e x) :=
    (gval_check_map_l tower.order Z gen f.generic e checks x _).mpr rfl
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨A,q,B,L,quot⟩ := fe_quotient_exists_l Z zE e inj full tower.graph gen hH X
  have cs := charts Z tower.graph gen quot (fun r hr => closed _ _
    (gen.proper _ r.generic).1 (fn0_of_function_l (ZF.modelsKP Z) hr)) img
  obtain ⟨U,r,biso,forward,_⟩ := internal_collapse Z tower.graph gen zE cs col
  obtain ⟨x,_,fx⟩ := forward (ft_class_l Z tower.graph gen f) mem
  have idfull : ∀ a y, EJ.mem y a ↔ ∃ z, EJ.mem z a ∧ z = y := by simp
  have eq : x = i.map (ft_class_l Z tower.graph gen f) :=
    collapse_agrees (a := ft_class_l Z tower.graph gen f) Z tower.graph gen cs col biso zE.1 id idfull id idfull mem fx
  exact ⟨X,tr,closed,e,inj,full,ground,A,q,B,L,U,r,quot,biso,br,eq ▸ fx⟩

theorem full_map_maximality_with_inaccessibles
    (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ)
    (t : Tower I k ω δ V P R) (g : Generic_d D P R P J)
    (i : FullMap (ft_structure_l Z t.graph g) EJ) (f : Ft_rep_m I J)
    (κ : D.Domain) {φ : Matrix}
    (box : ∀ x b, Rd_entry_d (M:=D) x b f.graph → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat EJ φ (i.map (ft_class_l Z t.graph g f)) := by
  obtain ⟨_,tr,closed,e,inj,full,ground,_,_,_,_,_,_,quot,iso,br,coll⟩ :=
    chart_of_full_map C t g wf sc i f
  exact quotient_maximality_with_inaccessibles C wf enum onto high sc t g tr closed
    e inj full ground quot iso br coll κ box level

end UltimateL.CoveringInternal
