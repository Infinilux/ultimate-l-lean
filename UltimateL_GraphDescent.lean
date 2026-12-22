import UltimateL_SeedDescentReflection
import UltimateL_PrelimGraphSeed

/-!
# Reading a hypothetical descending part using the actual inverse graph

Unlike no_descent, the argument below does not assume external
well-foundedness of the target of the factor. The set of values of
the alleged bad graphs is separated inside the common extension.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}
    {P R X T : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
    (order : OrderGraph M P R) (gen : Generic_d M P R P G)
    {e : M.Domain → E.Domain} (ze : E.Models ZF) (inj : Function.Injective e)
    (full : ∀ x y, E.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    {H : E.Domain} (hH : ∀ y, E.mem y H ↔ ∃ b, G b ∧ e b = y)
    (zw : W.Models ZF) {d : E.Domain → W.Domain}
    (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y)
    {ι : N.Domain → W.Domain}
    (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order gen

include zw in
private theorem image_values (B S σ : W.Domain) :
    ∃ U, ∀ y, W.mem y U ↔ W.mem y B ∧ ∃ a, W.mem a S ∧ GraphSeed_d σ a y := by
  obtainₛ U,read := ⟪y ∈ B | ∃ a ∈ S, graphSeed_sat_l(σ,a,y)⟫
  exact ⟨U,read⟩

include ze inj full hH zw fd fi in
theorem internal_no_descent
    (selects : ∀ s r : Ft_rep_m I G, Fe_bounded_d Z X s →
      Fe_bounded_d Z X r → (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r))
    {j : (F).Domain → N.Domain} (pe : Pe_d (M:=F) (N:=N) j)
    {σ : W.Domain}
    (read : ∀ r : Ft_rep_m I G, ∀ y, GraphSeed_d σ (d (e r.graph)) y ↔
      y = ι (j (ft_class_l Z order gen r)))
    {S : E.Domain} (bad : Descent (e X) H (e T) S) : False := by
  obtain ⟨A,allowed⟩ := fe_allowed_exists_l (E := E) ze (e X) (e X) H
  have rep (a : E.Domain) (ha : E.mem a S) :
      ∃ r : Ft_rep_m I G, Fe_bounded_d Z X r ∧ e r.graph = a := by
    obtain ⟨ax,fn,_⟩ := bad.2 a ha
    obtain ⟨r,hr,fr,er⟩ := fe_allowed_rep_l Z ze.1 e inj full hH allowed
      ((allowed a).mpr ⟨ax,fn⟩)
    exact ⟨r,⟨hr,fr⟩,er⟩
  obtain ⟨p,img⟩ := ft_image_total_l Z order gen X
  obtain ⟨U,gu⟩ := image_values zw (ι (j p)) (d S) σ
  let val := fun r => ι (j (ft_class_l Z order gen r))
  have enters (r : Ft_rep_m I G) (br : Fe_bounded_d Z X r) (hr : E.mem (e r.graph) S) :
      W.mem (val r) U := by
    have rp := (mem_image_iff Z order gen img).mpr
      ⟨r,rfl,fn0_function_l (ZF.modelsKP Z) br.2⟩
    exact (gu _).mpr ⟨(fi _ _).mpr ⟨_,(mem_iff pe (ft_class_l Z order gen r) p).mp rp,rfl⟩,
      _,(fd _ _).mpr ⟨_,hr,rfl⟩,(read r _).mpr rfl⟩
  obtain ⟨a,ha,_⟩ := bad.1
  obtain ⟨r,br,rfl⟩ := rep a ha
  obtain ⟨u,hu,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zw) ⟨_,enters r br ha⟩
  obtain ⟨_,t,ht,tu⟩ := (gu u).mp hu
  obtain ⟨v,hv,rfl⟩ := (fd _ _).mp ht
  obtain ⟨s,bs,rfl⟩ := rep v hv
  obtain rfl := (read s u).mp tu
  obtain ⟨b,hb,step⟩ := (bad.2 _ hv).2.2
  obtain ⟨f,bf,rfl⟩ := rep b hb
  have desc := (ft_class_member_l Z order gen f s).mpr ((selects f s bf bs).mp step)
  exact min (val f) (enters f bf hb) ((fi _ _).mpr ⟨_,(mem_iff pe (ft_class_l Z order gen f) (ft_class_l Z order gen s)).mp desc,rfl⟩)

section
variable {j : M.Domain → N.Domain} (el : Pe_d (M:=M) (N:=N) j)
    (n : N.Models KP) (c : M.Models ZFC)
    {ω δ V : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) δ V)
    (refines : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) ω V P)
    (g : Generic_d M P R P (Induced M N j P))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "G₀" => Induced M N j P
include order el n hw rank refines ze inj full zw fd fi g

theorem graph_no_descent
    (ii : Function.Injective ι) (di : Function.Injective d)
    (ground : ∀ y, E.mem y H ↔ ∃ b, Induced M N j P b ∧ e b = y)
    (selects : ∀ s r : Ft_rep_m Ic G₀, Fe_bounded_d Zc X s →
      Fe_bounded_d Zc X r → (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d Ic s r))
    {σ : W.Domain} (graph : ∀ x y, Rd_entry_d (d (e x)) y σ ↔ y = ι (j x))
    {S : E.Domain} (bad : Descent (e X) H (e T) S) : False := by
  have read (r : Ft_rep_m Ic G₀) (y : W.Domain) :
      GraphSeed_d σ (d (e r.graph)) y ↔ y = ι (factor el n Zc order g (ft_class_l Zc order g r)) := by
    rw [factor_class el n Zc order g r]
    exact graph_seed el (ZF.modelsKP Zc) n zw (di.comp inj) (image_full_comp_l e d full fd)
      ii fi graph r y
  exact internal_no_descent Zc order g ze inj full ground zw fd fi selects
    (elementary el n c hw rank refines order g) read bad
end
end UltimateL.Seed
