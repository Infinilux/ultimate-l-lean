import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHNestedReady
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

/- One bounded predicate for the interpretation of a fixed formula
on a variable transitive set. This lets the ambient model assemble
the serial relation for all levels, instead of appealing to an
external sequence of individual local choices. -/
noncomputable def ghSlide_m : {n d : Nat} → Formula 1 n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, _, e => .mem (s.bind e) (t.bind e)
  | _, _, .atom r hr ts, _, e => .atom r hr (ts.bind e)
  | _, _, .neg φ, A, e => .neg (ghSlide_m φ A e)
  | _, _, .conj φ ψ, A, e => .conj (ghSlide_m φ A e) (ghSlide_m ψ A e)
  | _, _, .disj φ ψ, A, e => .disj (ghSlide_m φ A e) (ghSlide_m ψ A e)
  | _, _, .imp φ ψ, A, e => .imp (ghSlide_m φ A e) (ghSlide_m ψ A e)
  | _, _, .iff φ ψ, A, e => .iff (ghSlide_m φ A e) (ghSlide_m ψ A e)
  | _, _, .existsE φ, A, e => Formula.existsMem A
      (ghSlide_m φ A.weaken (Fin.cases .newest (fun i => (e i).weaken)))
  | _, _, .forallE φ, A, e => Formula.forallMem A
      (ghSlide_m φ A.weaken (Fin.cases .newest (fun i => (e i).weaken)))

theorem gh_slide_delta {n d} (φ : Formula 1 n) (A : Term d) (e : Fin n → Term d) :
    (ghSlide_m φ A e).IsDelta0 := by
  induction φ generalizing d with
  | falsum => exact .falsum
  | truth => exact .truth
  | mem => exact .mem _ _
  | atom => exact .atom _ _ _
  | neg φ ih => exact .neg (ih ..)
  | conj φ ψ ih jh => exact .conj (ih ..) (jh ..)
  | disj φ ψ ih jh => exact .disj (ih ..) (jh ..)
  | imp φ ψ ih jh => exact .imp (ih ..) (jh ..)
  | iff φ ψ ih jh => exact .iff (ih ..) (jh ..)
  | existsE φ ih => exact .existsMem _ (ih ..)
  | forallE φ ih => exact .forallMem _ (ih ..)

theorem gh_slide_closed {n d} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (A : Term d) (e : Fin n → Term d) (ha : A.freeSupport = []) (he : ∀ i, (e i).freeSupport = []) :
    (ghSlide_m φ A e).FreeClosed := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum | truth => exact trivial
  case mem s t =>
    exact ⟨(Definitional.Term.freeSupport_bind_of_closed e he s).trans cl.1,
      (Definitional.Term.freeSupport_bind_of_closed e he t).trans cl.2⟩
  case atom _ _ ts =>
    exact (Definitional.TermVector.freeClosed_bind_iff_of_closed e he ts).mpr cl
  case neg φ ih => exact ih cl _ _ ha he
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    exact ⟨ih cl.1 A e ha he,jh cl.2 A e ha he⟩
  case existsE φ ih | forallE φ ih =>
    exact ⟨⟨rfl,by simpa using ha⟩,ih cl A.weaken _ (by simpa using ha)
      (Fin.cases rfl (fun i => by simpa using he i))⟩

variable (tc : M.TransitiveSet C) (cn : Nonempty {x // M.mem x C})
local_alias "N" => rt_model_l C cn

include tc in
private theorem gh_slide_atom {n d} (φ : Formula 1 n) (cl : φ.FreeClosed) (bd : φ.IsDelta0)
    (η : Env N n) (ρ : Env M d) (e : Fin n → Term d)
    (he : ∀ i, (e i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (φ.bind e) ↔ Formula.satisfies η φ := by
  rw [Formula.satisfies_bind]
  exact (lr_env_congr_l φ cl _ (image_env_l Subtype.val η) he).trans (rt_model_delta_l tc cn bd η).symm

include tc in
theorem gh_slide_sat {n d} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (η : Env N n) (ρ : Env M d) (c : Term d) (e : Fin n → Term d) (hc : c.eval ρ = C)
    (he : ∀ i, (e i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (ghSlide_m φ c e) ↔ Formula.satisfies η φ := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum | truth => simp only [ghSlide_m, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff]
  case mem s t =>
    exact gh_slide_atom tc cn (.mem s t) cl (.mem _ _) η ρ e he
  case atom r hr ts =>
    exact gh_slide_atom tc cn (.atom r hr ts) cl (.atom _ _ _) η ρ e he
  case neg φ ih => simpa only [ghSlide_m,Formula.satisfies_neg_iff] using not_congr (ih cl η ρ c e hc he)
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    simp only [ghSlide_m,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,ih cl.1 η ρ c e hc he,jh cl.2 η ρ c e hc he]
  case existsE φ ih | forallE φ ih =>
    have tr (x : N.Domain) := ih cl (η.push x) (ρ.push x.val) c.weaken
      (Fin.cases .newest (fun i => (e i).weaken)) (by simpa using hc)
      (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ x.val (e i)).trans (he i)))
    first
    | simp only [ghSlide_m,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,hc]
      exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,(tr ⟨x,hx⟩).mp h⟩,
        fun ⟨x,h⟩ => ⟨x.val,x.property,(tr x).mpr h⟩⟩
    | simp only [ghSlide_m,Formula.satisfies_forall_iff,Formula.satisfies_forallMem_iff,hc]
      exact ⟨fun h x => (tr x).mp (h x.val x.property),fun h x hx => (tr ⟨x,hx⟩).mpr (h ⟨x,hx⟩)⟩

#print axioms gh_slide_sat
end UltimateL.Intro.RankMarker
