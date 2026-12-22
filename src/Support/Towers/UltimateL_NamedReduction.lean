import UltimateL_NamedCuts
import UltimateL_NamedPullback
import UltimateL_PrelimNamedConflict
import UltimateL_NamedRead

/-!
# No common chart and rejection over an arbitrary countable ground

All evaluation, comparison and recovery steps are performed inside
the three models. The ground relation need not be externally well
founded. The last lemma specialises the rank-selection interface to
arbitrarily high inaccessible cardinals.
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

/-- A single local coordinate is the value of the chosen representative
on some ground argument. This does not require fixing any particular
choice of trace in the statement. -/
def NamedStart.Reads {a : Parameters D} {J O : D.Domain} {K : D.Domain → Prop}
    (s : NamedStart C a J O K) (τ : (rt_model_l s.z.B s.z.nb).Domain) : Prop :=
  ∃ t b u, Rd_entry_d (M:=D) t b a.f ∧
    Qval_d (rt_model_l s.z.B s.z.nb) s.z.p s.z.r s.z.p
      (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)
      τ u ∧ s.z.m u = s.z.e b

/-- For either tower, after the two parameter lemmas, this yields the
actual Π₂ statement in the original forcing extension. -/
theorem tower_reduction_of_cuts (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (select : AdmitsCuts C δ)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (gen : Generic_d D P R P J) (gp : J b₀)
    (v : Fin n → D.Domain) (idx : Fin n) {u : (EJ).Domain}
    (ta : Qval_d D P R P J (v idx) u) (κ : D.Domain) {φ : Matrix}
    (box : ∀ t b, Rd_entry_d (M:=D) t b f → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧ (k = .countable → D.IsCardinalSuccessor I κ ω))
    (read : ∀ p, J p → Entry_d D p b₀ R →
      ∀ μ θ (a : Parameters D), Parameters.ForInput a k ω κ δ μ θ V P R p f →
      a.Data I →
      ∀ J' O K, ∀ s : NamedStart C a J' O K,
      ∀ h : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
      (∀ i, (s.z.j (h i)).val = v i) → s.Reads C (h idx)) :
    Maximality.Sat EJ φ u := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,w,hp,pb,nw,rej⟩ := common_rejection C tower.order gen gp φ ta bad
  obtain ⟨μ,B,base,lim,dm,small,ki,fi,wi,tv⟩ := parameter_cut C tower.omega tower.limit.1 κ f w v

  obtain ⟨θ,a,spec,_,_,_,_,J',O,real,K,s,h,eq⟩ :=
    parameter_of_cuts C enum onto select sc tower (gen.proper p hp).1 lim dm base ki fi v tv
  obtain ⟨t,b,x,tb,val,same⟩ := read p hp pb μ θ a spec real.toData J' O K s h eq
  have cl : (a.kind = .full → κ = a.delta ∨ D.IsCardinalSuccessor I κ a.omega) ∧
      (a.kind = .countable → D.IsCardinalSuccessor I κ a.omega) := by
    rw [spec.kind,spec.delta,spec.omega]
    exact level
  rw [spec.representative] at tb
  obtain ⟨_,bound,modal⟩ := use_level C real.toRankData (box t b tb) cl
  apply s.no_rejection real.toRankData (spec.lam.symm ▸ lim)
    (V:=B) (spec.lam.symm ▸ base) (spec.lam.symm ▸ small) bound modal
    ((eq idx).symm ▸ tv idx) wi (spec.tower.symm ▸ nw) val same
  rw [spec.tower,spec.order,spec.condition,eq]
  exact rej

theorem countable_chart_maximality_of_cuts
    (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (select : AdmitsCuts C δ)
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
  apply tower_reduction_of_cuts C enum onto select sc tower gen hb v 12 ta κ box level
  intro p hp pb μ θ a spec data J' O K s h eq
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
  obtain ⟨e,inj,full,env,H',B',C',q',U',r',u',hH',hc,val⟩ :=
    s.chart_values data.toRankData localForce
  have sc' : SupercompactAt I a.delta := spec.delta.symm ▸ sc
  rw [←ex] at tr closed table
  rw [←et,←spec.tower] at table
  rw [←spec.tower] at closed
  obtain ⟨l,y,edge,same⟩ := s.read_chart data sc' (h 1) (h 2) tr closed table
    inj full env hH' hc
  exact ⟨l,y,u',edge,val,same⟩

end UltimateL.CoveringInternal

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {k : Kind} {ω δ V P R κ p X Y Q T f b w : D.Domain}
    {φ : Matrix} {v : Fin 10 → D.Domain}

theorem countable_no_bad_chart_of_cuts
    (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (select : AdmitsCuts C δ)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (hp : D.mem p P) (tr : D.TransitiveSet X)
    (closed : ∀ a r, D.mem a P → Fn0_d a X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω))
    (forced : ForcedChart D P R P p b X T f v)
    (nw : Name_d D P w)
    (rej : Rejects D P R P p φ (v 9) w) : False := by
  obtain ⟨J,gen,gp⟩ := internal_generic_l tower.order enum onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  obtain ⟨e,checks,_⟩ := check_map_l tower.order Z gen gp
  have ground x : Gval_d D P R P J x (e x) :=
    (gval_check_map_l tower.order Z gen gp e checks x _).mpr rfl
  obtain ⟨H,A,B,q,U,r,u,hH,chart,ta⟩ := forced.read Z tower.order gen e ground gp
  have sat := countable_chart_maximality_of_cuts C enum onto select sc tower gen
    (gen.upward p b gp forced.base forced.below) tr closed table e ground hH chart κ box level
  obtain ⟨x,wx⟩ := name_value_l (R:=R) (z:=P) (U:=J) nw
  obtain ⟨y,hy⟩ := sat x
  exact rejected_generic Z tower.order gen φ ta wx gp rej y hy

theorem countable_no_bad_chart_internal
    (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (hp : D.mem p P) (tr : D.TransitiveSet X)
    (closed : ∀ a r, D.mem a P → Fn0_d a X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω))
    (forced : ForcedChart D P R P p b X T f v)
    (nw : Name_d D P w)
    (rej : Rejects D P R P p φ (v 9) w) : False := by
  exact countable_no_bad_chart_of_cuts C enum onto (UnboundedInaccessibles.admits C high)
    sc tower hp tr closed table box level forced nw rej

end UltimateL.CoveringInternal
