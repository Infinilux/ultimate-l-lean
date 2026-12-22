import UltimateL_ChartPullback
import UltimateL_SeedValue

/-!
# Transfer from the actual set-sized chart to the ground representative

The statement retains the extra high inaccessible cuts used in this
formalization. It no longer assumes a name in the local model, an
interpretation of that name, or agreement of either generic collapse
with the ground evaluator.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro



universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
    {k : Kind} {ω δ V P R κ f b₀ : D.Domain} {J : D.Domain → Prop}
    {n : Nat}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "EJ" => extension_l D (ZFC.models_zf_l C) P R P J


theorem chart_maximality_with_inaccessibles
    (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (gen : Generic_d D P R P J) (gp : J b₀)
    {X T Y D' : D.Domain} (tr : D.TransitiveSet X)
    (closed : ∀ p r, D.mem p P → Fn0_d p X r → D.mem r X)
    (table : Fe_table_d false X P X Y D' T)
    (en : D.Domain → (EJ).Domain) (ground : ∀ x, Gval_d D P R P J x (en x))
    {H B C₀ q U r u : (EJ).Domain}
    (hH : ∀ y, (EJ).mem y H ↔ ∃ p, J p ∧ en p = y)
    (chart : Chart (en X) H (en T) (en f) B C₀ q U r u)
    (κ : D.Domain) {φ : Matrix}
    (box : ∀ t b, Rd_entry_d (M:=D) t b f → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat EJ φ u := by
  obtain ⟨b,t,hb,forced,ta⟩ := original_chart Z tower.order gen en ground hH gp chart
  let v : Fin 13 → D.Domain := Fin.cases b₀ (Fin.cases X (Fin.cases T t))
  apply tower_reduction C wf enum onto high sc tower gen hb v 12 ta κ box level
  intro p hp pb μ θ a spec data _ J' O K s h eq
  have low := forced.strengthen Z tower.order (gen.proper b hb).1
    (gen.proper p hp).1 (gen.proper p hp).2 pb
  let t' := fun i : Fin 10 => h i.succ.succ.succ
  have eb : (s.z.j (h 0)).val = b₀ := eq 0
  have ex : (s.z.j (h 1)).val = X := eq 1
  have et : (s.z.j (h 2)).val = T := eq 2
  have et' : (fun i => (s.z.j (t' i)).val) = t := funext fun i => eq i.succ.succ.succ
  have localForce : ForcedChart D a.tower a.towerOrder a.tower a.p
      (s.z.j (h 0)).val (s.z.j (h 1)).val (s.z.j (h 2)).val a.f
      (fun i => (s.z.j (t' i)).val) := by
    rw [spec.tower,spec.order,spec.condition,spec.representative,eb,ex,et,et']
    exact low
  obtain ⟨e,inj,full,ground',H',B',C',q',U',r',u',hH',hc,val⟩ :=
    s.chart_values data.toRankData localForce
  have sc' : SupercompactAt I a.delta := spec.delta.symm ▸ sc
  rw [←ex] at tr closed table
  rw [←et,←spec.tower] at table
  rw [←spec.tower] at closed
  obtain ⟨jX, img⟩ := ft_image_total_l (ZFC.models_zf_l s.z.c) s.z.tower.graph s.z.g (h 1)
  have iso := s.factor_iso data sc' wf img
  obtain ⟨l,y,edge,same⟩ := s.read_chart_of_factor_iso data (h 1) (h 2) tr closed table
    inj full ground' hH' hc img iso
  exact ⟨l,y,u',edge,val,same⟩

end UltimateL.CoveringInternal
