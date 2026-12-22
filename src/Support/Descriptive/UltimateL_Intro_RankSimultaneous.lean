import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import UltimateL_Intro_RankMarker

/-!
# Simultaneous reflection to one rank model of a UB-relative HOD

For any model of ultimateZFC, compactness produces another model
with the same first-order theory, a universally Baire A there, and
one rank segment of HOD inside L(A,ℝ) having that whole theory.
These are semantic assertions for standard formulas; no nonstandard
truth predicate or assumption of external well-foundedness is involved.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}




namespace RankMarker

noncomputable def both (φ ψ : Sentence) : Sentence :=
  Sentence.ofFormula (.conj φ.formula ψ.formula) ⟨φ.freeClosed,ψ.freeClosed⟩

theorem both_iff (φ ψ : Sentence) :
    M.SatisfiesSentence (both φ ψ) ↔ M.SatisfiesSentence φ ∧ M.SatisfiesSentence ψ := by
  obtain ⟨x⟩ := M.nonempty
  let f := fun _ : FreeVarId => x
  rw [← sat_at _ f]
  exact (Formula.satisfies_conj_iff ..).trans (and_congr (sat_at _ f) (sat_at _ f))

def Queries (M : Structure.{u}) (q : Test) : Prop :=
  ∃ φ, M.SatisfiesSentence φ ∧ q = query φ

private theorem collect (cm : M.Models ZFC) (L : List Test)
    (good : ∀ q, q ∈ L → Queries M q) :
    ∃ φ, M.SatisfiesSentence φ ∧
      ∀ (D : Structure.{v}), D.SatisfiesSentence φ →
        ∀ q, q ∈ L → ∃ ψ, q = query ψ ∧ M.SatisfiesSentence ψ ∧ D.SatisfiesSentence ψ := by
  induction L with
  | nil => exact ⟨Axioms.extensionality,cm.2 _ (.zf .extensionality),by simp⟩
  | cons q L ih =>
    obtain ⟨ψ,hψ,rfl⟩ := good q (List.mem_cons_self ..)
    obtain ⟨φ,hφ,all⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
    refine ⟨both ψ φ,(both_iff ..).mpr ⟨hψ,hφ⟩,?_⟩
    intro D hd t ht
    obtain ⟨dψ,dφ⟩ := (both_iff ..).mp hd
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨ψ,rfl,hψ,dψ⟩
    · exact all D dφ t ht

theorem finite (M : Structure.{0}) (cm : M.Models ultimateZFC)
    (L : List Test) (good : ∀ q, q ∈ L → Queries M q) :
    ∃ X, ∀ q, q ∈ L → Holds (M := M) q X := by
  obtain ⟨C,u⟩ := models_ultimateZFC.mp cm
  let Z := ZFC.models_zf_l C
  obtain ⟨φ,hφ,read⟩ := collect.{0,0} C L good
  obtain ⟨w,R,Γ,hr,hg⟩ := topGround Z
  obtain ⟨A,hA,S,s,d,hd⟩ := u.reflect_rank Z hr hg φ hφ
  let W := ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
  let X := d.X.val.val
  have mark : Mark Z X :=
    ⟨w,R,A,S,hr,((hg _).mp hA).1,((hg _).mp hA).2,s,d,rfl⟩
  refine ⟨X,?_⟩
  intro q hq
  obtain ⟨ψ,rfl,hψ,dψ⟩ := read _ hd q hq
  exact (query_iff Z ψ X).mpr ⟨mark,hψ,
    (cut_read (relativeHOD_inner Z s.transitive) W d ψ ⟨fun _ => X,fun _ => X⟩ rfl).mpr dψ⟩

/-- Equality of *standard* first-order theories. -/
def Equiv (M : Structure.{u}) (N : Structure.{v}) : Prop :=
  ∀ φ, M.SatisfiesSentence φ ↔ N.SatisfiesSentence φ

theorem equiv_of_imp (h : ∀ φ, M.SatisfiesSentence φ → N.SatisfiesSentence φ) :
    Equiv M N := by
  refine fun φ => ⟨h φ,?_⟩
  intro ht
  exact Classical.byContradiction fun bad =>
    satisfies_negative.mp (h _ (satisfies_negative.mpr bad)) ht

theorem Equiv.transfer (h : Equiv M N) (ne : Extensional N)
    {T : YesMetaZFC.SetTheory.Theory} (cm : M.Models T) : N.Models T :=
  ⟨ne,fun φ hφ => (h φ).mp (cm.2 _ hφ)⟩

theorem rank_ext (Z : M.Models ZF) (d : RankCut Z) : Extensional (d.model Z) := by
  have tr := v_transitive_l _ d.rank
  constructor
  intro x y h
  apply Subtype.ext
  apply Z.1.eq_of_same_members
  intro z
  exact ⟨fun hx => (h ⟨z,tr _ x.property z hx⟩).mp hx,
    fun hy => (h ⟨z,tr _ y.property z hy⟩).mpr hy⟩

/-- The ambient model may change by elementary equivalence. Both the
new ambient model and one of its HOD rank segments satisfy *every*
standard sentence true in the input model, and conversely. -/
theorem simultaneous (M : Structure.{0}) (cm : M.Models ultimateZFC) :
    ∃ (V : Structure.{0}) (C : V.Models ZFC), Equiv M V ∧
      (∃ f : Nat → V.Domain, Function.Surjective f) ∧ ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧
        UniversalBaire (M := V) w R A ∧ ∃ s : Seed (M := V) A R S,
          let Y := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) s.transitive)
          ∃ d : RankCut Y, Equiv M (d.model Y) := by
  obtain ⟨U,cu,a,tests⟩ := parameter_compactness (Queries M) (fun L good =>
    ⟨M,(models_ultimateZFC.mp cm).choose,(finite M cm L good)⟩)
  let ρ : Env U 1 := ⟨fun _ => a,fun _ => a⟩
  obtain ⟨V,_,th,η,tr,cnt⟩ := FirstOrderSemantics.countable_env_l U cu.1 ρ
  let X := η.bound 0
  have C := (th ZFC).mpr cu
  have r (q : Test) (s : Queries M q) : Holds (M := V) q X := by
    exact (Formula.closed_env_l q.erase q.closed (ρ := η) (η := ⟨fun _ => X,fun _ => X⟩)
      (funext (Fin.cases rfl fun i => i.elim0))).mp ((tr q.erase q.closed).mp (tests q s))
  let Z := ZFC.models_zf_l C
  have every φ (h : M.SatisfiesSentence φ) :=
    (query_iff Z φ X).mp (r _ ⟨φ,h,rfl⟩)
  have same := equiv_of_imp (N := V) fun φ h => (every φ h).2.1
  obtain ⟨w,R,A,S,hr,hs,ub,s,d,eq⟩ := (every _ (cm.2 _ (.inl (.zf .extensionality)))).1
  let Y := ZFC.models_zf_l (relativeHOD_zfc Z s.transitive)
  refine ⟨V,C,same,cnt,w,R,A,S,hr,hs,ub,s,d,equiv_of_imp ?_⟩
  intro φ h
  exact (cut_read (relativeHOD_inner Z s.transitive) Y d φ ⟨fun _ => X,fun _ => X⟩ eq).mp
    (every φ h).2.2

/-- A failure in *any* model of the base theory would therefore persist
in a single ZFC rank model of a relative HOD. The original model need
not be the new ambient model or even embed into it. -/
theorem failure_cut (M : Structure.{0}) (cm : M.Models ultimateZFC)
    (bad : ¬ M.SatisfiesSentence pointwiseSentence) :
    ∃ (V : Structure.{0}) (C : V.Models ZFC),
      (∃ f : Nat → V.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l C) ∧
      ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧
        UniversalBaire (M := V) w R A ∧ ∃ s : Seed (M := V) A R S,
          let Y := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) s.transitive)
          ∃ d : RankCut Y, (d.model Y).Models ultimateZFC ∧
            ¬ (d.model Y).SatisfiesSentence pointwiseSentence := by
  obtain ⟨V,C,h,cnt,w,R,A,S,hr,hs,ub,s,d,k⟩ := simultaneous M cm
  have model := h.transfer C.1 cm
  obtain ⟨_,u⟩ := models_ultimateZFC.mp model
  exact ⟨V,C,cnt,u,w,R,A,S,hr,hs,ub,s,d,k.transfer (rank_ext _ d) cm,
    fun p => bad ((k _).mpr p)⟩

end RankMarker
end UltimateL.Intro
