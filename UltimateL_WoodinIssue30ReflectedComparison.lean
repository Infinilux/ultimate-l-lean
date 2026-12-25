import UltimateL_WoodinIssue30FiniteComparison
import YesMetaZFC.Model.SetTheory.LevyReflection
/-!
# Issue 30: a genuinely reflected rank for the fixed comparison

The inverse collapse π and the small factor σ need preserve only
one common finite list on the reflected rank. The pointwise
triangle σ ∘ j = π then supplies the required instances for j.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker


def Correct {H V : Structure.{0}} (F : List Lr_formula) (k : H.Domain → V.Domain) : Prop :=
  ∀ q ∈ F, ∀ ρ : Env H q.1,
    Formula.satisfies ρ q.2.val ↔ Formula.satisfies (image_env_l k ρ) q.2.val

theorem Correct.comp {H V D : Structure.{0}} {F : List Lr_formula}
    {i : H.Domain → V.Domain} {k : V.Domain → D.Domain}
    (a : Correct F i) (b : Correct F k) : Correct F (k ∘ i) :=
  fun q h ρ => (a q h ρ).trans (b q h (image_env_l i ρ))

noncomputable def question : Request → Lr_formula
  | .law s => ⟨0,s.formula,s.freeClosed⟩
  | .preserves n φ => by
    classical
    exact if h : Definitional.Formula.FreeClosed φ then ⟨n,φ,h⟩
      else ⟨0,.truth,by simp [Definitional.Formula.FreeClosed]⟩

theorem Correct.sentence {H V : Structure.{0}} {L : List Request} {i : H.Domain → V.Domain}
    (h : Correct (L.map question) i) (s : Sentence) (hs : .law s ∈ L)
    (ok : V.SatisfiesSentence s) : H.SatisfiesSentence s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env H 0 := ⟨Fin.elim0,f⟩
  apply (h _ (List.mem_map.mpr ⟨.law s,hs,rfl⟩) ρ).mpr
  have eq : image_env_l i ρ = (⟨Fin.elim0,i ∘ f⟩ : Env V 0) := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext fun t => t.elim0,rfl⟩
  change Formula.satisfies (image_env_l i ρ) s.formula
  rw [eq]
  exact (Structure.satisfiesSentence_iff _ _).mp ok _

def BaseLaws (A : Diagram) (L : List Request) : Prop :=
  ∀ s, .law s ∈ L → ZF s → A.M.SatisfiesSentence s ∧ A.N.SatisfiesSentence s

theorem via_factor {A : Diagram} {V : Structure.{0}} (C : V.Models ZFC)
    {L : List Request} (base : BaseLaws A L)
    {π : A.W.Domain → V.Domain} {σ : A.K.Domain → V.Domain}
    (collapse : Correct (L.map question) π) (factor : Correct (L.map question) σ)
    (triangle : ∀ z, σ (A.j z) = π z) : Admits A L := by
  refine ⟨?_,fun s hs ax => factor.sentence s hs (C.2 s ax),?_⟩
  · intro s hs ax
    exact ⟨(base s hs ax).1,collapse.sentence s hs ((ZFC.models_zf_l C).2 s ax),(base s hs ax).2⟩
  · intro n φ hp hc ρ
    have mem : (⟨n,φ,hc⟩ : Lr_formula) ∈ L.map question := by
      apply List.mem_map.mpr
      refine ⟨.preserves n φ,hp,?_⟩
      simp only [question,dite_eq_left hc]
    apply (collapse _ mem ρ).trans
    have h : image_env_l σ (image_env_l A.j ρ) = image_env_l π ρ := by
      unfold image_env_l
      rw [Env.mk.injEq]
      exact ⟨funext fun t => triangle _,funext fun t => triangle _⟩
    rw [← h]
    exact (factor _ mem (image_env_l A.j ρ)).symm

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem reflect_finite (F : List Lr_formula) (pack : V.Domain) :
    ∃ θ X, V_d I θ X ∧ V.IsLimitOrdinal θ ∧ V.mem pack X ∧
      ∃ ne : Nonempty {x // V.mem x X}, Correct (H:=rt_model_l X ne) (V:=V) F Subtype.val := by
  obtain ⟨θ,X,rank,lim,px,reflect⟩ := ZF.lr_finite_l I Z F pack
  let ne : Nonempty {x // V.mem x X} := ⟨⟨pack,px⟩⟩
  obtain ⟨d,R,mdl,rel⟩ := smdl_membership_l I Z (X:=X) ⟨pack,px⟩
  refine ⟨θ,X,rank,lim,px,ne,?_⟩
  intro q h ρ
  let η : Env (smdl_structure_l I (R:=R) mdl.2.1) q.1 := ⟨ρ.bound,ρ.free⟩
  apply (smem_formula_l I (c:=d) ⟨mdl,rel⟩ ne q.2.val ρ).trans
  exact (lr_model_l I mdl rel (v_transitive_l I rank) q.2.val q.2.property (reflect q h)
    (image_env_l Subtype.val ρ) η (fun _ => rfl)).symm

theorem reflected_comparison (ψ : Relative.Rt_form_m 4) :
    ∃ L : List Request, ∀ (pack : V.Domain) (extra : List Lr_formula),
      ∃ θ X, V_d I θ X ∧ V.IsLimitOrdinal θ ∧ V.mem pack X ∧
        ∃ ne : Nonempty {x // V.mem x X},
          let T := rt_model_l X ne
          Correct (H:=T) (V:=V) (L.map question ++ extra) Subtype.val ∧
          ∀ (A : Diagram), BaseLaws A L → Input ψ A →
            ∀ (π : A.W.Domain → T.Domain) (σ : A.K.Domain → T.Domain),
              Correct (L.map question) π → Correct (L.map question) σ →
              (∀ z, σ (A.j z) = π z) → Output ψ A := by
  obtain ⟨L,works⟩ := finite_comparison ψ
  refine ⟨L,?_⟩
  intro pack extra
  obtain ⟨θ,X,rank,lim,px,ne,good⟩ := reflect_finite C (L.map question ++ extra) pack
  refine ⟨θ,X,rank,lim,px,ne,good,?_⟩
  intro A base input π σ collapse factor triangle
  have small : Correct (H:=rt_model_l X ne) (V:=V) (L.map question) Subtype.val :=
    fun q h => good q (List.mem_append.mpr (.inl h))
  exact works A (via_factor C base (collapse.comp small) (factor.comp small)
    (fun z => congrArg Subtype.val (triangle z))) input

#print axioms reflected_comparison
#print axioms via_factor
#print axioms reflect_finite
end UltimateL.Intro.WeakCollapse.FiniteShell
