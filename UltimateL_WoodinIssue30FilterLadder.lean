import UltimateL_WoodinIssue30StageRows
/-!
# A simultaneous trace of the higher tower for the given lower condition

At a selected height the full generic is restricted to the actual
tower order. For every bounded collapse cut and every requested lower
height there is a single higher tower reading that entire cut.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


open UltimateL.Sealing ProductLevy
variable {K W : Structure.{0}}

open Ultra
variable {N : Structure.{0}}
def StageCut (e : FullMap W N) (G : N.Domain) (Q p : W.Domain) :=
  N.mem (e.map p) G ∧ W.mem p Q

structure Ladder (kw : W.Models KP) (e : FullMap W N) (j : W.Domain → K.Domain)
    (n l a u : W.Domain) (H G : N.Domain) : Prop where
  low : W.mem n l
  support : W.IsUnionOf u a
  start : N.mem (e.map a) G
  seed : ∀ p, N.mem (e.map p) G → HasSeed j p
  ready : ∃ d, W.mem d l ∧ ReadyStage kw d u
  atStage : ∀ d, W.mem d l → ReadyStage kw d u →
    ∃ Q T, RankOrder kw n d Q T ∧ Generic_d W Q T Q (StageCut e G Q)
  above : ∀ α δ, W.mem α l → W.mem δ l →
    ∃ γ Q T A P S U, W.mem γ l ∧ W.mem α γ ∧ W.mem δ γ ∧
      ReadyStage kw γ u ∧ RankOrder kw n γ Q T ∧ Generic_d W Q T Q (StageCut e G Q) ∧
      Standard kw n α A P S ∧ (∀ z, N.mem z U ↔ N.mem z (e.map P) ∧ N.mem z H) ∧
      Table e P (StageCut e G Q) U

variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ}
  {R : List Request} {ψ : Rt_form_m 4} (s : SmallFactor D Λ V b R ψ)

theorem SmallFactor.ladder {Q : D.right.Domain} {A B S : D.left.Domain} {H : M.Domain}
    (m : s.FullMatch Q A B S H) (hw : M.IsOmega w) (q : OnStages Φ)
    (idq : identityQ ∈ Φ)
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m) :
    Ladder s.native D.groundMap s.j D.wLeft s.stages.l s.stages.a s.stages.u H s.G := by
  have ow := s.source_omega hw
  have wl := s.stages.top.2.1
  have give (t : s.stages.Stage) :
      RankOrder s.native D.wLeft t.height t.Q t.R ∧
      Generic_d D.left t.Q t.R t.Q (StageCut D.groundMap s.G t.Q) := by
    rw [←ow]
    exact ⟨⟨t.level,t.rank,t.order.carrier,t.order.order⟩,s.low_generic t⟩
  refine ⟨ow ▸ wl,s.stages.top.2.2.2.2,(s.selected _).mpr s.stages.start,
    fun _ h => s.selected_seed q idq h,?_,?_,?_⟩
  · obtain ⟨d,dl,_,wd,all⟩ := s.stages.cofinal _ wl
    exact ⟨d,dl,wd,all⟩
  · intro d dl rd
    obtain ⟨L,P,T,v,o,g⟩ := s.stages.below d dl rd.1
    have hl := rd.2 L v
    let t : s.stages.Stage := ⟨d,L,P,T,dl,rd.1,v,o,hl,g hl⟩
    exact ⟨P,T,give t⟩
  · intro α δ al dl
    obtain ⟨P,U,⟨⟨_,_,A',S',std,_⟩,r,read⟩,cut⟩ := m.all_prefixes hw q act al
    obtain ⟨t,at',dt,rt,_⟩ := s.room al dl r r
    obtain ⟨d,ld,td,wd,all⟩ := s.stages.cofinal _ t.below
    obtain ⟨L,P',T,v,o,g⟩ := s.stages.below d ld wd
    have hl := all L v
    let u : s.stages.Stage := ⟨d,L,P',T,ld,wd,v,o,hl,g hl⟩
    have tr := (v_ordinal_l (kp_pair_l s.native) v).transitive _ td
    exact ⟨d,P',T,A',P,S',U,ld,tr _ at',tr _ dt,⟨wd,all⟩,(give u).1,(give u).2,std,
      cut,s.raise_table q r u (tr _ rt) read⟩

#print axioms SmallFactor.ladder
end UltimateL.Intro.WeakCollapse.Steel66
