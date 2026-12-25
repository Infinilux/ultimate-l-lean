import UltimateL_WoodinGHSteelHCTwoForcing
import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Pmax Descriptive
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}}

/-- Bounded formulas with parameters inside a transitive set have their
actual ambient truth there, without any theory/modelhood hypothesis on
the set. -/
theorem gh_steel_stage_delta {n : Nat} {D : M.Domain} (tr : M.TransitiveSet D)
    {φ : Formula 1 n} (h : φ.IsDelta0) (ρ : Env M n)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D) :
    Lr_env_d D ρ.free φ ρ.bound ↔ Formula.satisfies ρ φ := by
  induction h with
  | falsum => exact (Formula.satisfies_falsum_iff _).symm
  | truth => exact (Formula.satisfies_truth_iff _).symm
  | mem s t => exact (Formula.satisfies_mem_iff ..).symm
  | atom r hr ts => rfl
  | neg _ ih => exact not_congr (ih ρ bound free) |>.trans (Formula.satisfies_neg_iff ..).symm
  | conj _ _ ih jh => exact (and_congr (ih ρ bound free) (jh ρ bound free)).trans (Formula.satisfies_conj_iff ..).symm
  | disj _ _ ih jh => exact (or_congr (ih ρ bound free) (jh ρ bound free)).trans (Formula.satisfies_disj_iff ..).symm
  | imp _ _ ih jh => exact (imp_congr (ih ρ bound free) (jh ρ bound free)).trans (Formula.satisfies_imp_iff ..).symm
  | iff _ _ ih jh => exact (iff_congr (ih ρ bound free) (jh ρ bound free)).trans (Formula.satisfies_iff_iff ..).symm
  | forallMem t h ih =>
    have ht : M.mem (t.eval ρ) D := by cases t with | bound i => exact bound i | free i => exact free i
    simp only [Formula.forallMem,Lr_env_d]
    have wk (x : M.Domain) : t.weaken.eval (⟨Fin.cases x ρ.bound,ρ.free⟩ : Env M (_+1)) = t.eval ρ := by cases t <;> rfl
    simp only [wk]
    have row x : (ρ.push x).bound = Fin.cases x ρ.bound := funext (Fin.cases rfl (fun _ => rfl))
    refine Iff.trans ?_ (Formula.satisfies_forallMem_iff ..).symm
    constructor
    · intro all x hx
      have hd := tr (t.eval ρ) ht x hx
      apply (ih (ρ.push x) (Fin.cases hd bound) free).mp
      rw [row x]
      exact all x hd hx
    · intro all x hd hx
      have h := (ih (ρ.push x) (Fin.cases hd bound) free).mpr (all x hx)
      rw [row x] at h
      exact h
  | existsMem t h ih =>
    have ht : M.mem (t.eval ρ) D := by cases t with | bound i => exact bound i | free i => exact free i
    simp only [Formula.existsMem,Lr_env_d]
    have wk (x : M.Domain) : t.weaken.eval (⟨Fin.cases x ρ.bound,ρ.free⟩ : Env M (_+1)) = t.eval ρ := by cases t <;> rfl
    simp only [wk]
    have row x : (ρ.push x).bound = Fin.cases x ρ.bound := funext (Fin.cases rfl (fun _ => rfl))
    refine Iff.trans ?_ (Formula.satisfies_existsMem_iff ..).symm
    constructor
    · rintro ⟨x,hd,hx,body⟩
      refine ⟨x,hx,(ih (ρ.push x) (Fin.cases hd bound) free).mp ?_⟩
      rw [row x]
      exact body
    · rintro ⟨x,hx,body⟩
      have hd := tr (t.eval ρ) ht x hx
      have h := (ih (ρ.push x) (Fin.cases hd bound) free).mpr body
      rw [row x] at h
      exact ⟨x,hd,hx,h⟩


/-- Lower the already verified two-predicate HC compiler to one
bounded set formula, retaining both literal real predicates. -/
noncomputable def ghSteelBiLower_m :
    {n d : Nat} → SteelBiFormula n → Term d → Term d → Term d →
      (Fin n → Term d) → Formula 1 d
  | _, _, .mono i φ, A, B, R, v => rt_lower_m φ (if i then B else A) R v
  | _, _, .neg φ, A, B, R, v => .neg (ghSteelBiLower_m φ A B R v)
  | _, _, .conj φ ψ, A, B, R, v => .conj (ghSteelBiLower_m φ A B R v) (ghSteelBiLower_m ψ A B R v)
  | _, _, .existsR φ, A, B, R, v => Formula.existsMem R
      (ghSteelBiLower_m φ A.weaken B.weaken R.weaken (Fin.cases .newest (fun i => (v i).weaken)))

theorem gh_steel_bi_lower_delta {n d} (φ : SteelBiFormula n) (A B R : Term d) (v : Fin n → Term d) :
    (ghSteelBiLower_m φ A B R v).IsDelta0 := by
  induction φ generalizing d with
  | mono i φ => exact rt_lower_delta_l φ _ _ _
  | neg _ ih => exact .neg (ih ..)
  | conj _ _ ih jh => exact .conj (ih ..) (jh ..)
  | existsR _ ih => exact .existsMem _ (ih ..)

theorem gh_steel_bi_lower_closed {n d} (φ : SteelBiFormula n) (A B R : Term d) (v : Fin n → Term d)
    (hA : A.freeSupport = []) (hB : B.freeSupport = []) (hR : R.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) : (ghSteelBiLower_m φ A B R v).FreeClosed := by
  induction φ generalizing d with
  | mono i φ =>
    exact rt_lower_closed_l φ _ _ _ (by cases i <;> assumption) hR hv
  | neg _ ih => exact ih _ _ _ _ hA hB hR hv
  | conj _ _ ih jh => exact ⟨ih _ _ _ _ hA hB hR hv,jh _ _ _ _ hA hB hR hv⟩
  | existsR _ ih =>
    exact ⟨⟨rfl,by simpa using hR⟩,ih _ _ _ _ (by simpa using hA) (by simpa using hB)
      (by simpa using hR) (Fin.cases rfl (fun i => by simpa using hv i))⟩

theorem gh_steel_bi_lower_sat {n d} (e : Extensional M) (φ : SteelBiFormula n)
    (ρ : Env M d) (A B R : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (ghSteelBiLower_m φ A B R v) ↔
      φ.read (fun i => if i then B.eval ρ else A.eval ρ) (R.eval ρ) (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | mono i φ => cases i <;> exact rt_lower_sat_l e φ ρ _ _ v
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ..))
  | conj _ _ ih jh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ..) (jh ..))
  | @existsR n φ ih =>
    refine (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun x => and_congr_right fun _ => ?_)
    let v' : Fin (n+1) → Term (d+1) := Fin.cases .newest (fun i => (v i).weaken)
    have val : (fun i => (v' i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun i => by simp only [v',Fin.cases_succ,Definitional.Term.eval_weaken]))
    simpa only [val,Definitional.Term.eval_weaken] using ih (ρ.push x) A.weaken B.weaken R.weaken v'

/-- Actual HC test with a literal A,B and full real set R, and its
two fixed natural-index code reals f,g. This is Δ0, even though the
original HC quantifiers are not bounded set-theoretic quantifiers. -/
noncomputable def ghSteelHCStage_m {d : Nat} (φ : HcTwoFormula 0)
    (A B R f g : Term d) : Formula 1 d :=
  ghSteelBiLower_m (steel_hc_bi_compile φ (0 : Fin 2) 1 Fin.elim0) A B R
    (Fin.cases f (fun _ => g))

theorem gh_steel_hc_stage_delta {d : Nat} (φ : HcTwoFormula 0) (A B R f g : Term d) :
    (ghSteelHCStage_m φ A B R f g).IsDelta0 := gh_steel_bi_lower_delta .. 

theorem gh_steel_hc_stage_closed {d : Nat} (φ : HcTwoFormula 0) (A B R f g : Term d)
    (a : A.freeSupport = []) (b : B.freeSupport = []) (r : R.freeSupport = [])
    (s : f.freeSupport = []) (t : g.freeSupport = []) :
    (ghSteelHCStage_m φ A B R f g).FreeClosed :=
  gh_steel_bi_lower_closed _ _ _ _ _ a b r (Fin.cases s (fun _ => t))

theorem gh_steel_hc_stage_sat (Z : M.Models ZF) {w o : M.Domain} (hw : M.IsOmega w)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (empty : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
    {d : Nat} (φ : HcTwoFormula 0) (ρ : Env M d) (A B R f g : Term d)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (R.eval ρ))
    (subA : M.MemberSubset (A.eval ρ) (R.eval ρ))
    (subB : M.MemberSubset (B.eval ρ) (R.eval ρ))
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w (f.eval ρ) (g.eval ρ)) :
    Formula.satisfies ρ (ghSteelHCStage_m φ A B R f g) ↔
      φ.truth (Kh_counted_d w) (A.eval ρ) (B.eval ρ) Fin.elim0 := by
  have row : (fun i => ((Fin.cases f (fun _ => g) : Fin 2 → Term d) i).eval ρ) =
      (Fin.cases (f.eval ρ) (fun _ => g.eval ρ) : Fin 2 → M.Domain) :=
    funext (Fin.cases rfl (fun _ => rfl))
  have real x : M.mem x (R.eval ρ) ↔ Fn0_d w w x :=
    (ba.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  unfold ghSteelHCStage_m
  refine (gh_steel_bi_lower_sat Z.1 ..).trans ?_
  rw [row]
  exact steel_hc_bi_compile_correct Z hw dc empty ow real subA subB φ 0 1 Fin.elim0
    (Fin.cases (f.eval ρ) (fun _ => g.eval ρ)) Fin.elim0 (by
      have one : (1 : Fin 2) = (0 : Fin 1).succ := by decide
      rw [one,Fin.cases_succ,Fin.cases_zero]
      exact idx) (fun i => Fin.elim0 i)

/-- The exact first-stage test can be evaluated in any transitive level
containing the full real set and these actual parameters. The level
need not satisfy ZF; only the ambient model does. -/
theorem gh_steel_hc_stage_truth (Z : M.Models ZF) {w o D A B R f g : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (empty : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (subA : M.MemberSubset A R) (subB : M.MemberSubset B R)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g)
    (tr : M.TransitiveSet D) (a : M.mem A D) (b : M.mem B D) (r : M.mem R D)
    (s : M.mem f D) (t : M.mem g D) (φ : HcTwoFormula 0) :
    Lr_env_d D (fun _ => A)
      (ghSteelHCStage_m φ (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
      (fun i => [A,B,R,f,g].get i) ↔ φ.truth (Kh_counted_d w) A B Fin.elim0 := by
  let ρ : Env M 5 := ⟨fun i => [A,B,R,f,g].get i,fun _ => A⟩
  have params : ∀ i, M.mem (ρ.bound i) D := Fin.cases a (Fin.cases b (Fin.cases r
    (Fin.cases s (Fin.cases t (fun i => Fin.elim0 i)))))
  exact (gh_steel_stage_delta tr (gh_steel_hc_stage_delta ..) ρ params (fun _ => a)).trans
    (gh_steel_hc_stage_sat Z hw dc empty ow φ ρ _ _ _ _ _ ba subA subB idx)

end UltimateL.Intro.RankMarker
