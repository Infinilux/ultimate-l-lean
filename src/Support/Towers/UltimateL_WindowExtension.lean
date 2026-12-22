import UltimateL_CaptureWide
import UltimateL_WindowLos
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # Elementary extension with ZFC ranks of prescribed cofinality

Given a regular cardinal δ, a single elementary extension has arbitrarily
high cardinals Θ of cofinality jδ whose VΘ satisfies every standard axiom
of ZFC. No inaccessibles are assumed or claimed. The bound may be a new
element in the elementary extension, not just an old constant.
-/
namespace UltimateL.Window
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics InnerModel Internal
open YesMetaZFC.Model
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

set_predicate WindowRank / windowRank_m (δ A T) in M using I, Z.1 satisfies windowRank_sat_l :=
  ⟪A ∈ T ∧ ∃ θ, v_sat_l(θ,T) ∧ Formula.satisfies_isCardinal_iff(θ) ∧
    Formula.satisfies_isLimitOrdinal_iff(θ) ∧ Formula.satisfies_isCofinality_iff(δ,θ)⟫

noncomputable def localSentence (s : Sentence) : Formula 1 1 :=
  lr_rel_m s.formula .newest (fun i => .bound i.succ)

theorem localClosed (s : Sentence) : (localSentence s).FreeClosed :=
  lr_rel_closed_l s.formula s.freeClosed .newest (fun i => .bound i.succ) rfl (fun _ => rfl)

def LocalTruth (T : M.Domain) : Prop :=
  ∀ s : Sentence, ZFC s → Formula.satisfies (⟨fun _ => T,fun _ => T⟩ : Env M 1) (localSentence s)

def Rich (δ : M.Domain) : Prop := ∀ A, ∃ T, WindowRank C δ A T ∧ LocalTruth (M:=M) T

theorem Rich.cut {δ : M.Domain} (h : Rich C δ) (μ : M.Domain) (ord : M.IsOrdinal μ) :
    ∃ θ, M.mem μ θ ∧ M.IsCardinal I θ ∧ M.IsLimitOrdinal θ ∧ M.IsCofinality I δ θ ∧
      ∃ T, V_d I θ T ∧ ∀ n, (rt_model_l T n).Models ZFC := by
  obtain ⟨T,⟨mt,θ,rank,card,lim,cof⟩,truth⟩ := h μ
  have tr := v_transitive_l I rank
  refine ⟨θ,ZF.v_ordinal_height_l Z rank ord mt,card,lim,cof,T,rank,fun n =>
    ⟨rt_model_ext_l C.1 tr n,fun s hs => ?_⟩⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (sc_relative_sat_l tr n s.formula s.freeClosed ⟨Fin.elim0,f⟩
    (⟨fun _ => T,fun _ => T⟩ : Env M 1) .newest (fun i => .bound i.succ)
    rfl (fun i => Fin.elim0 i)).mp (truth s hs)

theorem simultaneous {δ : M.Domain} (reg : M.IsRegularCardinal I δ)
    (A : Index → M.Domain) : ∃ T : Index → M.Domain,
    (∀ i, WindowRank C δ (A i) (T i)) ∧
    ∀ i (s : Sentence), ZFC s → (⟨0,s.formula,s.freeClosed⟩ : Lr_formula) ∈ i →
      Formula.satisfies (⟨fun _ => T i,fun _ => T i⟩ : Env M 1) (localSentence s) := by
  have ex (i : Index) : ∃ T, WindowRank C δ (A i) T ∧ ∀ q ∈ i, Lr_reflect_d q.2.val T := by
    obtain ⟨θ,T,h,c,l,cf,a,r⟩ := CaptureModel.levy_reflection_regular I C reg i (A i)
    exact ⟨T,⟨a,θ,h,c,l,cf⟩,r⟩
  obtain ⟨T,t⟩ := Classical.axiomOfChoice ex
  refine ⟨T,fun i => (t i).1,?_⟩
  intro i s hs old
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => T i⟩
  have tr := (t i).2 ⟨0,s.formula,s.freeClosed⟩ old ρ (fun i => Fin.elim0 i)
  exact (Formula.closed_env_l (localSentence s) (localClosed s)
    (ρ:=ρ.push (T i)) (η:=⟨fun _ => T i,fun _ => T i⟩)
    (funext (Fin.cases rfl (fun j => Fin.elim0 j)))).mp
      (tr.mp ((Structure.satisfiesSentence_iff M s).mp (C.2 s hs) ρ.free))

theorem rich_power {δ : M.Domain} (reg : M.IsRegularCardinal I δ)
    {U : Filter Index} (u : U.IsUltrafilter) (fine : ∀ q, U.sets (fun i => q ∈ i)) :
    Rich (models u C) (diag M U δ) := by
  intro a
  obtain ⟨A,rfl⟩ := Germ_l.exists_rep_l U (A:=fun _ => M.Domain) a
  obtain ⟨T,r,h⟩ := simultaneous C reg A
  let ρ (i) : Env M 3 := ⟨Fin.cases δ (Fin.cases (A i) (fun _ => T i)),fun _ => T i⟩
  let η : Env (power M U) 3 :=
    ⟨fun x => ofSeq M U (fun i => (ρ i).bound x), fun x => ofSeq M U (fun i => (ρ i).free x)⟩
  refine ⟨ofSeq M U T,?_,?_⟩
  · apply (windowRank_sat_l (models u C) η .newest (.bound 1) (.bound 2)).mp
    apply (los u C _ (by simp -implicitDefEqProofs) ρ).mpr
    exact U.upward U.univ_mem (fun i _ =>
      (windowRank_sat_l C (ρ i) .newest (.bound 1) (.bound 2)).mpr (r i))
  · intro s hs
    apply (los u C (localSentence s) (localClosed s)
      (fun i => ⟨fun _ => T i, fun _ => T i⟩)).mpr
    exact U.upward (fine ⟨0,s.formula,s.freeClosed⟩) (fun i => h i s hs)

theorem elementary_extension {δ : M.Domain} (reg : M.IsRegularCardinal I δ) :
    ∃ N : Structure.{u}, ∃ CN : N.Models ZFC,
      ∃ j : M.Domain → N.Domain, Pe_d (M:=M) (N:=N) j ∧ Rich CN (j δ) := by
  obtain ⟨U,u,fine⟩ := fine_ultrafilter
  exact ⟨power M U,models u C,diag M U,elementary u C,rich_power C reg u fine⟩

end UltimateL.Window
