import UltimateL_WindowQuotient
import UltimateL_InternalTowerOrdinal
import UltimateL_CaptureChart
import UltimateL_CaptureRichChart

/-! # Maximality for arbitrary models, reduced to choice of the upper rank
The high-cut selection rule is requested only in elementary hulls
satisfying Rich. No external well-foundedness of any model is needed. -/
namespace UltimateL.TowerCopy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
local_alias "D" => extension_l M Z P R P G


variable (cuts : ∀ (A : Structure.{u}) (CA : A.Models ZFC) d, Window.Rich CA d → AdmitsCuts CA d)
    (sc : SupercompactAt I δ)
include tower gen cuts sc

section GivenCopy

variable {e : M.Domain → D.Domain} (ei : Function.Injective e)
    (ef : ∀ x y, D.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    (ev : ∀ x, Gval_d M P R P G x (e x))
    (i : FullMap N D) (hi : ∀ p, Ct_copy_d CM tower.graph gen e p (i.map p))
include ei ef ev hi

theorem full_map_of_cuts (r : Ft_rep_m I G)
    (κ : M.Domain) {φ : Matrix}
    (box : ∀ x b, Rd_entry_d (M:=M) x b r.graph → MatrixDirectedBox CM φ κ b)
    (level : (k = .full → κ = δ ∨ M.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → M.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat D φ (i.map (ft_class_l Z tower.graph gen r)) := by
  obtain ⟨X,tr,closed,_,_,_,_,_,_,quot,iso,br,coll⟩ :=
    chart_of_full_map_internal CM tower gen sc i r ei ef ev hi
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ev
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  have zE := preserves_zf_l tower.order Z gen
  have ch := Seed.chart_of_quotient Z tower.graph gen zE.1 ei ef hH table zE quot iso br coll
  exact chart_maximality_of_cuts CM cuts sc tower gen r.generic tr closed table
    e ev hH ch κ box level

theorem omega_one_of_cuts {w l p : N.Domain} (img : Ft_image_d Z tower.graph gen ω w)
    (succ : N.IsCardinalSuccessor IN l w) {φ : Matrix}
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat D φ (i.map p) := by
  obtain ⟨κ,hκ,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (tower.omega.isOrdinal (ZF.modelsKP Z))
  obtain ⟨f,eq,ok⟩ := Seed.pointwise_box CM tower gen hκ img succ box
  rw [←eq]
  exact full_map_of_cuts CM tower gen cuts sc ei ef ev i hi f κ ok
    ⟨fun _ => .inr hκ,fun _ => hκ⟩

theorem delta_of_cuts (full : k = .full)
    {φ : Matrix} {l p : N.Domain} (old : Gval_d M P R P G δ (i.map l))
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat D φ (i.map p) := by
  obtain ⟨d,im⟩ := ft_image_total_l Z tower.graph gen δ
  have cmp := internal_ordinal_comparison CM tower gen e ei ef ev sc
    (fun q => bounded_quotient_of_cuts CM cuts tower gen sc ei ef ev q) i hi
    (v_ordinal_l I tower.rank) im
  obtain ⟨r,eq,ok⟩ := Seed.pointwise_box_at CM tower gen im (cmp.2 l old) box
  rw [←eq]
  exact full_map_of_cuts CM tower gen cuts sc ei ef ev i hi r δ ok
    ⟨fun _ => .inl rfl,fun ct => by cases ct.symm.trans full⟩

end GivenCopy

/-- Both towers at once.  In the second clause the cardinal is
the old δ, not j δ; the map and both distinguished arguments are
constructed from the given generic.  Every value of i has a
witness in a genuine internal set-sized Mostowski collapse. -/
theorem theorem_2_1_of_cuts :
    ∃ (e : FullMap M D) (i : FullMap N D) (w l d : N.Domain),
      (∀ x, Gval_d M P R P G x (e.map x)) ∧
      (∀ p, Ct_copy_d CM tower.graph gen e.map p (i.map p)) ∧
      Ft_image_d Z tower.graph gen ω w ∧ N.IsCardinalSuccessor IN l w ∧
      i.map d = e.map δ ∧
      (∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ l p →
        Maximality.Sat D φ (i.map p)) ∧
      (k = .full → ∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ d p →
        Maximality.Sat D φ (i.map p)) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨e,checks,ef,ei⟩ := check_map_l tower.order Z gen hb
  have ev x := (gval_check_map_l tower.order Z gen hb e checks x (e x)).mpr rfl
  have good : ∀ {X : M.Domain} {A q B L : D.Domain},
      Fe_quotient_d Z (G:=G) e X A q B L → Wf_rel_d B L :=
    fun q => bounded_quotient_of_cuts CM cuts tower gen sc ei ef ev q
  obtain ⟨i,hi⟩ := from_quotients CM tower gen e ei ef ev sc good
  obtain ⟨w,iw⟩ := ft_image_total_l Z tower.graph gen ω
  have ow := Seed.constant_ordinal CM tower gen (tower.omega.isOrdinal (ZF.modelsKP Z)) iw
  obtain ⟨l,hl,_⟩ := ZF.cardinalSuccessor_existsUnique (ZFC.models_zf_l CN) IN ow
  obtain ⟨d',id'⟩ := ft_image_total_l Z tower.graph gen δ
  obtain ⟨d,hd⟩ := (internal_ordinal_comparison CM tower gen e ei ef ev sc good i hi (v_ordinal_l I tower.rank) id').1
  exact ⟨⟨e,ei,ef⟩,i,w,l,d,ev,hi,iw,hl,Gval_d.unique_l tower.order Z gen hd (ev δ),
    fun _ _ box => omega_one_of_cuts CM tower gen cuts sc ei ef ev i hi iw hl box,
    fun full _ _ box => delta_of_cuts CM tower gen cuts sc ei ef ev i hi full hd box⟩

end UltimateL.TowerCopy
