import UltimateL_WoodinGHUBFixedScale
import UltimateL_SteelApprox
import UltimateL_WoodinGHSteelStationaryTranspose

/-! The old-witness selection step of Steel DMT 4.5(2).
Ground conditions, not Boolean values or an externally selected
family, decide a common measure-one part of a new relation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {P U : M.Domain} {G : M.Domain → Prop} (ord : Cond_order_d M P U P)
    (gen : Generic_d M P U P G)
local_alias "D" => extension_l M Z P U P G
variable (k : FullMap M D) (ground : ∀ x, Gval_d M P U P G x (k.map x))
local_alias "e" => k.map

include ord gen ground in
set_option maxHeartbeats 1700000 in
theorem gh_ub_ground_selection {X Y μ : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) P μ)
    (R : D.Domain) (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Rd_entry_d (e x) (e y) R) :
    ∃ A f, M.mem A μ ∧ M.IsSetFunctionFromTo I f A Y ∧
      ∀ x y, Rd_entry_d x y f → Rd_entry_d (e x) (e y) R := by
  obtain ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I X Y
  obtain ⟨T,pow⟩ := ZF.exists_powerSet Z P
  obtain ⟨F,ff,read⟩ := UltimateL.Sealing.Measure.truth_table Z ord gen k ground pow S R
  obtain ⟨Q,q⟩ := ZF.exists_powerSet Z X
  obtainₛ (point) H,hH,rows := ⟪p ∈ P ↦ A ∈ Q | ∀ x, x ∈ A ↔ x ∈ X ∧
    ∃ y ∈ Y, Slice(F,p,x,y)⟫ using I
  case value =>
    intro p _
    obtainₛ A,ha := ⟪x ∈ X | ∃ y ∈ Y, Slice(F,p,x,y)⟫
    exact ⟨A,(q A).mpr (fun x hx => ((ha x).mp hx).1),ha,
      fun B hb => Z.1.eq_of_same_members _ _ (fun x => (ha x).trans (hb x).symm)⟩
  obtain ⟨x,hx,point⟩ := UltimateL.Sealing.Measure.simultaneous Z ultra complete
    (fn0_of_function_l K hH) (fun B hb => (q B).mp hb)
  obtain ⟨y,hy,xy⟩ := total x hx
  obtain ⟨z,code⟩ := I.total x y
  obtain ⟨t,_,zt⟩ := ff.2.1 z ((prod z).mpr ⟨x,hx,y,hy,code⟩)
  obtain ⟨b,kb,br⟩ := xy
  have eq := kpair_unique_l D (preserves_zf_l ord Z gen).1 (image_kpair_l (N:=D) e k.full code) kb
  obtain ⟨p,gp,pt⟩ := (read z t zt).mp (eq.symm ▸ br)
  obtain ⟨A,_,pa⟩ := hH.2.2 p (gen.proper p gp).1
  have row := ((rows p A).mp pa).2
  have large := (point _ _ pa).mp ((row x).mpr ⟨hx,y,hy,z,t,code,zt,pt⟩)
  let φ : BinarySchema 2 := ⟨closedₛ UltimateL.Sealing.Measure.slice_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun l => [F,p].get l,fun _ => F⟩
  have sat x y : φ.denote ρ x y ↔ Slice (M:=M) F p x y := by
    simp only [φ,schema_eval,UltimateL.Sealing.Measure.slice_sat_l Z.1]
    rfl
  obtain ⟨f,fn,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=A) (Y:=Y) (by
    intro u ua
    obtain ⟨v,vy,sl⟩ := ((row u).mp ua).2
    exact ⟨v,vy,(sat u v).mpr sl⟩)
  refine ⟨A,f,large,fn,?_⟩
  intro u v uv
  obtain ⟨d,s,c,ds,ps⟩ := (sat u v).mp (law u v uv)
  exact ⟨e d,image_kpair_l e k.full c,(read d s ds).mpr ⟨p,gp,ps⟩⟩

include C in
theorem gh_ub_tower_complete {w δ V X μ : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) δ μ) :
    CompleteOn (M:=M) P μ := by
  obtain ⟨w',_,hw',w'δ,reg,strong,_,_⟩ := wd
  have wδ := (hw'.eq_l Z.1 hw) ▸ w'δ
  obtain ⟨b,bb⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ v,inv := ⟪invₛ(b)⟫ via bb
  have pv : M.MemberSubset P V := fun p hp => ((car p).mp hp).1.1
  obtain ⟨f,inj⟩ := ZF.exists_inclusionInjection Z I pv
  obtain ⟨_,h⟩ := ZF.exists_compositionInjection Z I inj inv.1
  exact CompleteOn.of_index_injection Z ultra.1.2.1 complete h

#print axioms gh_ub_ground_selection
#print axioms gh_ub_tower_complete
end UltimateL.Intro.RankMarker
