import UltimateL_InitialCapture
import UltimateL_SectionTwo
import UltimateL_CaptureNamed
import UltimateL_PrelimChoose

/-!
# Construct the common witnesses for §2 at a prescribed lower cut

Given an externally countable well-founded ground presentation, we first
choose K through a model capturing p. Thus π(p) really belongs to G.
The theorem keeps the caller's tower, representative f and cut λ, and
constructs both forcing graphs. It does not postulate σ₂-correctness.

The residual embedding supply of 2.8 and the label input in the countable
case are displayed separately. Neither is replaced by an axiom.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u v
variable {D : Structure.{u}}
local notation "pairing(" c ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "src(" z ")" => rt_model_l (Alignment.B z) (Alignment.nb z)
local notation "tgt(" a "," z ")" => rt_model_l (Parameters.thetaRank a) (Alignment.na z)

structure Start (C : D.Models ZFC) (a : Parameters D)
    (P R : D.Domain) (K : D.Domain → Prop) where
  z : Alignment C a P R K
  side : Side a pairing(C) P R
  gen : Generic_d D P R P K
  captured : ∃ X, K X ∧ Captures D X a.p
  b : src(z).Domain
  hb : (z.j b).val = a.p
  gb : Induced src(z) tgt(a,z) z.j z.p b
  f : src(z).Domain
  jf : (z.j f).val = a.f
  κ : src(z).Domain
  jκ : (z.j κ).val = a.kappa
  lam : src(z).Domain
  jlam : (z.j lam).val = a.lam

variable (C : D.Models ZFC) {a : Parameters D} {P R W : D.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem start_at (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (A : a.Data I)
    (sc : Intro.SupercompactAt I a.delta) (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta)
    (upper : a.Upper I W P R) (lift : CaptureLift a I)
    (labels : a.kind = .countable → Seed.CanLabel a I) :
    ∃ K, Nonempty (Start C a P R K) := by
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) A.towerData.omega).mp (wf.apply _)
  have side := named_side C std upper
  have strong := (inaccessible C sc).2.1
  obtain ⟨K,gen,X,kx,cap⟩ := initial_generic C enum onto A strong side
  obtain ⟨z⟩ := section_two C wf A strong strongTheta side gen lift labels
  obtain ⟨b,hb,gb⟩ := z.initial X kx cap
  have pre := named_preimage C z.nb z.na A.toRankData side gen z.range
  obtain ⟨f,jf⟩ := pre a.f (by simp [Parameters.lowNames])
  obtain ⟨κ,jκ⟩ := pre a.kappa (by simp [Parameters.lowNames])
  obtain ⟨lam,jlam⟩ := pre a.lam (by simp [Parameters.lowNames])
  exact ⟨K,⟨⟨z,side,gen,⟨X,kx,cap⟩,b,hb,gb,f,jf,κ,jκ,lam,jlam⟩⟩⟩

variable {k : Kind} {ω κ δ μ θ V p f B : D.Domain}

/-- Use the precise supplied μ and θ, rather than replacing the
reflected cuts by arbitrary inaccessible cardinals. -/
theorem start_at_cuts (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum)
    (sc : Intro.SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (dm : D.mem δ μ) (base : V_d I μ B) (ki : D.mem κ B)
    (fi : D.mem f B) (lt : D.mem μ θ) (reg : D.IsRegularCardinal I θ)
    (strong : D.IsStrongLimitCardinal I θ) :
    ∃ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      D.IsStrongLimitCardinal I a.theta ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        (EmbeddingSupply.{u,v} C a → (k = .countable → Seed.CanLabel a I) →
          ∃ K, Nonempty (Start C a J O K)) := by
  obtain ⟨a,spec,st,_,L,Q,S,T,J,O,real⟩ :=
    realize_at_inaccessible C sc tower cond dm base ki fi lt reg strong
  refine ⟨a,spec,st,L,Q,S,T,J,O,real,?_⟩
  intro supply labels
  have sc' : Intro.SupercompactAt I a.delta := spec.delta.symm ▸ sc
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) real.towerData.omega).mp (wf.apply _)
  exact start_at C wf enum onto real.toData sc' ⟨spec.theta.symm ▸ reg, st⟩ real.upper
    (named_lemma_2_8 (C := C) std sc' real.toData supply)
    (fun eq => labels (spec.kind.symm.trans eq))

theorem start_for_woodins (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (woods : D.SatisfiesSentence Axioms.woodin_proper)
    (sc : Intro.SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (dm : D.mem δ μ) (base : V_d I μ B) (ki : D.mem κ B)
    (fi : D.mem f B) :
    ∃ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      D.IsStrongLimitCardinal I a.theta ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        (EmbeddingSupply.{u,v} C a → (k = .countable → Seed.CanLabel a I) →
          ∃ K, Nonempty (Start C a J O K)) := by
  obtain ⟨θ,lt,_,reg,strong⟩ := woodin_cut C woods tower.omega (v_ordinal_l I base)
  exact ⟨θ,start_at_cuts C wf enum onto sc tower cond dm base ki fi lt reg strong⟩

end UltimateL.CoveringInternal
