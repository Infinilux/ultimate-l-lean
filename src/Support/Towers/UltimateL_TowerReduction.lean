import UltimateL_GroundConflict
import UltimateL_ParameterStart

/-!
# Theorem 2.1 reduced to the parameter readout and the pointwise box

Fix a genuine tower, an original generic and a name for the intended
parameter, with finitely many auxiliary coordinates. The counterexample
name and forcing condition are extracted *before* the cuts. The new
generic starts through a single elementary model capturing a common
strengthening. Neither the counterexample name nor its value is required
to belong to the elementary range.

This reduction works over an externally countable, well-founded model.
It uses arbitrarily high inaccessible cuts to carry out ZFC inside the
intermediate rank. The proper-class Woodin specialization follows.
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

def UnboundedInaccessibles : Prop :=
  ∀ μ, D.IsOrdinal μ →
    ∃ θ, D.mem μ θ ∧ D.IsRegularCardinal I θ ∧ D.IsStrongLimitCardinal I θ

theorem high_of_woodins (hw : D.IsOmega ω) (woods : D.SatisfiesSentence Axioms.woodin_proper) :
    UnboundedInaccessibles C := by
  intro μ ord
  obtain ⟨θ,lt,_,reg,strong⟩ := woodin_cut C woods hw ord
  exact ⟨θ,lt,reg,strong⟩

/-- The reflected cut contains every auxiliary coordinate as well as
the name of the counterexample. No regularity of μ is needed. -/
theorem parameter_cut (hw : D.IsOmega ω) (od : D.IsOrdinal δ)
    (κ f w : D.Domain) (v : Fin n → D.Domain) :
    ∃ μ B, V_d I μ B ∧ D.IsLimitOrdinal μ ∧ D.mem δ μ ∧
      CutSmall I μ B ∧ D.mem κ B ∧ D.mem f B ∧ D.mem w B ∧ ∀ i, D.mem (v i) B := by
  let ps : Fin (n+4) → D.Domain :=
    Fin.cases δ (Fin.cases κ (Fin.cases f (Fin.cases w v)))
  obtain ⟨A,_,read⟩ := ZF.finite_params_l I Z hw ps
  obtain ⟨μ,B,base,lim,av,small,_⟩ := reflect_cut C [] A
  have hit (i) := v_transitive_l I base _ av _ ((read (ps i)).mpr ⟨i,rfl⟩)
  exact ⟨μ,B,base,lim,ZF.v_ordinal_height_l Z base od (hit 0),
    small,hit (Fin.succ 0),hit (Fin.succ (Fin.succ 0)),
    hit (Fin.succ (Fin.succ (Fin.succ 0))),
    fun i => hit (i.succ.succ.succ.succ)⟩

theorem common_rejection (ord : Cond_order_d D P R P)
    (gen : Generic_d D P R P J) (gp : J b₀)
    (φ : Matrix) {τ : D.Domain} {u : (EJ).Domain} (ta : Qval_d D P R P J τ u)
    (bad : ¬ Maximality.Sat EJ φ u) :
    ∃ p w, J p ∧ Entry_d D p b₀ R ∧ Name_d D P w ∧ Rejects D P R P p φ τ w := by
  obtain ⟨q,w,gq,hw,f⟩ := original_failure Z ord gen φ ta bad
  obtain ⟨p,hp,pb,pq⟩ := gen.directed b₀ q gp gq
  have args : ∀ t : Term 2, Name_d D P (t.eval (argumentPair D τ w)) :=
    name_push (ρ := ⟨fun _ => τ,fun _ => τ⟩) (fun t => by cases t <;> exact qval_name_l ta) hw
  exact ⟨p,w,hp,pb,hw,(forces_regular_l ord Z (reject φ) _ args).1 q p
    (gen.proper q gq).1 ⟨(gen.proper p hp).1,(gen.proper p hp).2,pq⟩ f⟩

/-- A single local coordinate is the value of the chosen representative
on some ground argument. This does not require fixing any particular
choice of trace in the statement. -/
def Start.Reads {a : Parameters D} {J O : D.Domain} {K : D.Domain → Prop}
    (s : Start C a J O K) (τ : (rt_model_l s.z.B s.z.nb).Domain) : Prop :=
  ∃ t b u, Rd_entry_d (M:=D) t b a.f ∧
    Qval_d (rt_model_l s.z.B s.z.nb) s.z.p s.z.r s.z.p
      (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)
      τ u ∧ s.z.m u = s.z.e b


/-- The full tower also accepts the ω₁ box: δ-directed closure
already implies ω₁-directed closure since ω₁ ≤ δ. -/
theorem use_level {a : Parameters D} (data : a.RankData I)
    {φ : Matrix} {b : D.Domain}
    (box : MatrixDirectedBox C φ κ b)
    (level : (a.kind = .full → κ = a.delta ∨ D.IsCardinalSuccessor I κ a.omega) ∧
      (a.kind = .countable → D.IsCardinalSuccessor I κ a.omega)) :
    ∃ η, ClosureAt C a η ∧ MatrixDirectedBox C φ η b := by
  cases h : a.kind with
  | countable => exact ⟨κ,closure_countable C h (level.2 h),box⟩
  | full =>
    refine ⟨a.delta,closure_full C h,?_⟩
    have le : Sub D κ a.delta := by
      rcases level.1 h with eq|suc
      · exact eq ▸ (fun _ hx => hx)
      rcases suc.2.2 a.delta data.regular.isCardinal data.above with eq|lt
      · exact eq ▸ (fun _ hx => hx)
      exact data.regular.isCardinal.1.transitive _ lt
    exact fun P R z ord closed => box P R z ord (fun α hα => closed α (le _ hα))

/-- For either tower, after the two parameter lemmas, this yields the
actual Π₂ statement in the original forcing extension. -/
theorem tower_reduction (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (gen : Generic_d D P R P J) (gp : J b₀)
    (v : Fin n → D.Domain) (idx : Fin n) {u : (EJ).Domain}
    (ta : Qval_d D P R P J (v idx) u) (κ : D.Domain) {φ : Matrix}
    (box : ∀ t b, Rd_entry_d (M:=D) t b f → MatrixDirectedBox C φ κ b)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧ (k = .countable → D.IsCardinalSuccessor I κ ω))
    (read : ∀ p, J p → Entry_d D p b₀ R →
      ∀ μ θ (a : Parameters D), Parameters.ForInput a k ω κ δ μ θ V P R p f →
      a.Data I → D.IsStrongLimitCardinal I a.theta →
      ∀ J' O K, ∀ s : Start C a J' O K,
      ∀ h : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
      (∀ i, (s.z.j (h i)).val = v i) → s.Reads C (h idx)) :
    Maximality.Sat EJ φ u := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,w,hp,pb,nw,rej⟩ := common_rejection C tower.order gen gp φ ta bad
  obtain ⟨μ,B,base,lim,dm,small,ki,fi,wi,tv⟩ := parameter_cut C tower.omega tower.limit.1 κ f w v
  obtain ⟨θ,lt,reg,strong⟩ := high μ lim.1
  obtain ⟨a,spec,st,_,_,_,_,J',O,real,K,s,h,eq⟩ := parameter_at_cuts C wf enum onto sc tower
    (gen.proper p hp).1 dm base ki fi v tv lt reg strong
  obtain ⟨t,b,x,tb,val,same⟩ := read p hp pb μ θ a spec real.toData st J' O K s h eq
  have cl : (a.kind = .full → κ = a.delta ∨ D.IsCardinalSuccessor I κ a.omega) ∧
      (a.kind = .countable → D.IsCardinalSuccessor I κ a.omega) := by
    rw [spec.kind,spec.delta,spec.omega]
    exact level
  rw [spec.representative] at tb
  obtain ⟨_,bound,modal⟩ := use_level C real.toRankData (box t b tb) cl
  apply s.no_rejection wf real.toRankData (spec.lam.symm ▸ lim)
    (V:=B) (spec.lam.symm ▸ base) (spec.lam.symm ▸ small) bound modal
    ((eq idx).symm ▸ tv idx) wi (spec.tower.symm ▸ nw) val same
  rw [spec.tower,spec.order,spec.condition,eq]
  exact rej

end UltimateL.CoveringInternal
