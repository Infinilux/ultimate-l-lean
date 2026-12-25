import UltimateL_WoodinIssue30NamedImage
/-!
# Steel 6.5: recover an old name's coordinates inside the second hull

The one bounded seed X ∩ Vδ suffices. Quantification is restricted to
the old conditions in this seed, not all conditions in the bigger hull.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


section
variable (ext : Extensional M)
set_predicate AtSeed / atSeed_m (t Q c) in M using ext :=
  ⟪c ∈ t ∧ c ∈ Q ∧ ∃ U z, Formula.satisfies_isUnion_iff(U,c) ∧ Sp_inter_d(U,t,z) ∧ z ∈ c⟫

set_predicate SeedBit / seedBit_m (t Q a τ i j) in M using ext :=
  ⟪∃ c, AtSeed(t,Q,c) ∧ Accept(a,τ,i,j,c)⟫

set_predicate SeedReading / seedReading_m (w t Q a τ x) in M using ext :=
  ⟪Fn0_d(w,w,x) ∧ ∀ i ∈ w, ∀ j ∈ w, (Rd_entry_d(i,j,x) ↔ SeedBit(t,Q,a,τ,i,j))⟫
end

noncomputable def seedReading : UnarySchema 5 :=
  ⟨closedₛ seedReading_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩

namespace TraceStages.Stage
variable {s : TraceStages C w Λ V b X π K} (r : Stage s)

theorem recover (p : Prepared C w Λ V θ H b χ L B X)
    (f : MapOn X Φ π) (q : OnStages Φ) (hit : Sp_inter_d (M:=M) (π r.level) X t)
    (c : M.Domain) :
    AtSeed (M:=M) t (π r.Q) c ↔
      ∃ d, TraceFilter C w V X π d ∧ N.mem d r.Q ∧ π d = c := by
  have rk := (r.actual f q).2
  have dl : M.mem (π r.height) Λ := by
    have h := (f.mem _ _).mp r.below
    rwa [s.parameters.2.1] at h
  have support {d U : M.Domain} (dw : M.mem d (π r.level)) (hu : M.IsUnionOf U d) :
      M.MemberSubset U (π r.level) :=
    fun z zu => by
      obtain ⟨v,vd,zv⟩ := (hu z).mp zu
      have tr := v_transitive_l I rk
      exact tr v (tr d dw v vd) z zv
  constructor
  · rintro ⟨ct,cq,U,z,hu,hz,zc⟩
    obtain ⟨cx,cw⟩ := (hit c).mp ct
    obtain ⟨d,rfl⟩ := (f.range c).mp cx
    have hq := (f.mem _ _).mpr cq
    have cond := (q.cond (C:=C) f K s.n r.level d).mp ((r.order.carrier d).mp hq)
    rw [s.parameters.1] at cond
    have sel : Selected C w (π r.level) X (π d) :=
      ⟨cx,cond,U,z,hu,hit.comp_l (support cw hu) hz,zc⟩
    exact ⟨d,((p.stage_selected dl rk _).mp sel).1,hq,rfl⟩
  · rintro ⟨d,sel,hq,rfl⟩
    have dw := (r.contains f q _ sel).mp hq
    obtain ⟨cx,_,U,z,hu,hz,zc⟩ := sel
    exact ⟨(hit _).mpr ⟨cx,dw⟩,(f.mem _ _).mp hq,U,z,hu,
      hit.restrict_l (support dw hu) hz,zc⟩

theorem read (p : Prepared C w Λ V θ H b χ L B X)
    (f : MapOn X Φ π) (q : OnStages Φ) (test : acceptQ ∈ Φ)
    (hit : Sp_inter_d (M:=M) (π r.level) X t) (a τ i j : N.Domain) :
    SeedBit (M:=M) t (π r.Q) (π a) (π τ) (π i) (π j) ↔ Hit s r a τ i j := by
  constructor
  · rintro ⟨c,hc,z⟩
    obtain ⟨d,sel,dq,rfl⟩ := (r.recover p f q hit c).mp hc
    exact ⟨d,sel,dq,(f.accept (C:=C) test K a τ i j d).mpr z⟩
  · rintro ⟨d,sel,dq,z⟩
    exact ⟨π d,(r.recover p f q hit _).mpr ⟨d,sel,dq,rfl⟩,(f.accept (C:=C) test K a τ i j d).mp z⟩

end TraceStages.Stage
#print axioms TraceStages.Stage.recover
#print axioms TraceStages.Stage.read
end UltimateL.Intro.WeakCollapse.Steel66
