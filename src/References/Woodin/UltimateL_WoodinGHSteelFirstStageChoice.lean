import UltimateL_WoodinGHSteelSelectedFirstRead
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! Actual least witness height in Case 1. Neither the first stage nor
the witness on that stage is a hypothesis. The bounded stage truth
and parameter elimination are independent follow-up steps. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}}

/-- The existence clause of the existing selected first-stage query,
packaged as a unary schema for the internal ordinal minimum theorem. -/
private noncomputable def ghAnyStage_m {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) : Formula 1 d :=
  .existsE (.existsE
    (.conj (Relative.ja_value_m S.weaken.weaken α.weaken.weaken (.bound 1))
      (.conj (.mem A.weaken.weaken (.bound 1)) (.conj (.mem .newest (.bound 1))
        (.conj (Formula.subset .newest R.weaken.weaken)
          (ghSteelSelectedFormula φ Fin.elim0 w.weaken.weaken o.weaken.weaken f.weaken.weaken
            g.weaken.weaken R.weaken.weaken A.weaken.weaken .newest))))))

private theorem ghAnyStage_closed {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) (hS : S.freeSupport = [])
    (hw : w.freeSupport = []) (ho : o.freeSupport = []) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hR : R.freeSupport = []) (hA : A.freeSupport = [])
    (hα : α.freeSupport = []) : (ghAnyStage_m φ S w o f g R A α).FreeClosed := by
  simp only [ghAnyStage_m,Definitional.Formula.FreeClosed]
  exact ⟨Relative.ja_value_m_freeClosed _ _ _ (by simpa using hS) (by simpa using hα) rfl,
    ⟨by simpa using hA,rfl⟩,⟨rfl,rfl⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,by simpa using hR⟩,
    gh_steel_selected_formula_closed φ Fin.elim0 _ _ _ _ _ _ _ (fun i => Fin.elim0 i)
      (by simpa using hw) (by simpa using ho) (by simpa using hf) (by simpa using hg)
      (by simpa using hR) (by simpa using hA) rfl⟩

private theorem ghAnyStage_sat {d : Nat} (ext : Extensional M)
    (φ : HcTwoFormula 0) (ρ : Env M d) (S w o f g R A α : Term d) :
    Formula.satisfies ρ (ghAnyStage_m φ S w o f g R A α) ↔
      ∃ B, GhSteelSelectedWitnessAt (S.eval ρ) (w.eval ρ) (o.eval ρ) (f.eval ρ) (g.eval ρ)
        (R.eval ρ) (A.eval ρ) (α.eval ρ) B φ Fin.elim0 := by
  have zeroRow (ξ : Env M (d+2)) :
      (fun i => ((Fin.elim0 i : Term (d+2))).eval ξ) = (Fin.elim0 : Fin 0 → M.Domain) :=
    funext (fun i => Fin.elim0 i)
  simp only [ghAnyStage_m,GhSteelSelectedWitnessAt,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Relative.ja_value_sat_l,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,gh_steel_selected_formula_sat ext,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,
    Term.eval_bound_one_push,Term.eval_bound_zero_push,zeroRow]
  exact ⟨fun ⟨D,B,h⟩ => ⟨B,D,h⟩,fun ⟨B,D,h⟩ => ⟨D,B,h⟩⟩

def ghSteelFirstStageEnv (A R w S o f g : M.Domain) : Env M 7 :=
  ⟨fun i => [A,R,w,S,o,f,g].get i,fun _ => A⟩

/-- From any actual relative-stage witness, select the least native
ordinal with a witness, not a host least ordinal or a supplied cutoff. -/
theorem gh_steel_first_stage_exists (Z : M.Models ZF) (φ : HcTwoFormula 0)
    {A R w S o f g α B : M.Domain} (ord : M.IsOrdinal α)
    (witness : GhSteelSelectedWitnessAt S w o f g R A α B φ Fin.elim0) :
    ∃ β D B₀, GhSteelSelectedFirstStage φ (ghSteelFirstStageEnv A R w S o f g) β ∧
      Relative.Ja_value_d S β D ∧ M.mem A D ∧ M.mem B₀ D ∧ M.MemberSubset B₀ R ∧
      φ.truth (GhSteelSelectedHC w o f g R) A B₀ Fin.elim0 := by
  let ρ := ghSteelFirstStageEnv A R w S o f g
  let ψ : UnarySchema 7 := {code := closedₛ[ghAnyStage_closed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl]
    (ghAnyStage_m φ (.bound 4) (.bound 3) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest)}
  have read (i : M.Domain) : ψ.denote ρ i ↔ ∃ B, GhSteelSelectedWitnessAt S w o f g R A i B φ Fin.elim0 :=
    (UnarySchema.read_open _ _ ρ i).trans (ghAnyStage_sat Z.1 φ (ρ.push i)
      (.bound 4) (.bound 3) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest)
  obtain ⟨β,ob,hit,least⟩ := ZF.ordinal_min_l Z ψ ρ ord ((read α).mpr ⟨B,witness⟩)
  obtain ⟨B₀,D,lev,ha,hb,sub,true⟩ := (read β).mp hit
  have first : GhSteelSelectedFirstStage φ ρ β := ⟨ob,⟨B₀,D,lev,ha,hb,sub,true⟩,
    fun a ha B Bgood => least a ha ((read a).mpr ⟨B,Bgood⟩)⟩
  exact ⟨β,D,B₀,first,lev,ha,hb,sub,true⟩

/-- The source Case 1 hypothesis gives an arbitrary B in L(C*,R*) and
A in the same model. Put both in one actual Jensen level and apply the
internal least-witness selection. -/
theorem gh_steel_first_stage_of_relative_witness (Z : M.Models ZF) (φ : HcTwoFormula 0)
    {A R w S o f g B : M.Domain} (ha : Relative.La_d S A) (hb : Relative.La_d S B)
    (sub : M.MemberSubset B R) (truth : φ.truth (GhSteelSelectedHC w o f g R) A B Fin.elim0) :
    ∃ β D B₀, GhSteelSelectedFirstStage φ (ghSteelFirstStageEnv A R w S o f g) β ∧
      Relative.Ja_value_d S β D ∧ M.mem A D ∧ M.mem B₀ D ∧ M.MemberSubset B₀ R ∧
      φ.truth (GhSteelSelectedHC w o f g R) A B₀ Fin.elim0 := by
  let K := ZF.models_kpi_l Z
  obtain ⟨a,U,⟨oa,levA⟩,aU⟩ := ha
  obtain ⟨b,V,⟨ob,levB⟩,bV⟩ := hb
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | low | high
  · subst b
    have e := Relative.ja_value_unique_l S K levA levB
    exact gh_steel_first_stage_exists Z φ oa ⟨U,levA,aU,e.symm ▸ bV,sub,truth⟩
  · have inc := Relative.ja_mono_l S K (ob.transitive a low) levA levB
    exact gh_steel_first_stage_exists Z φ ob ⟨V,levB,inc A aU,bV,sub,truth⟩
  · have inc := Relative.ja_mono_l S K (oa.transitive b high) levB levA
    exact gh_steel_first_stage_exists Z φ oa ⟨U,levA,aU,inc B bV,sub,truth⟩

end UltimateL.Intro.RankMarker
