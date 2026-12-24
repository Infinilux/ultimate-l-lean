import UltimateL_WoodinGHNormNativeNames
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.Model.SetTheory.Truth.SetTruthReals

/-! Reflect one fixed formula to an actual relative Jensen stage.
This specializes the existing finite reflection to a generated
universe and uses truth in the genuine set structure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

private theorem norm_lr_rt_core {Q : M.Domain}
    (ne : Nonempty {x // M.mem x Q}) {n}
    (φ : Formula 0 n) (cl : φ.FreeClosed) (ρ : Env (rt_model_l Q ne) n) :
    Lr_env_d Q (fun _ => Q) (pure_raise_m φ) (fun i => (ρ.bound i).val) ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  have terms {k} (η : Env (rt_model_l Q ne) k) (t : Term k) (closed : t.freeSupport = []) :
      t.eval ⟨fun i => (η.bound i).val,fun _ => Q⟩ = (t.eval η).val := by
    cases t with
    | bound i => rfl
    | free i => simp at closed
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl <;>
    simp only [pure_raise_m,Lr_env_d,Definitional.Semantics.satisfies]
  case mem s t =>
    simp only [terms ρ s cl.1,terms ρ t cl.2]
    rfl
  case atom r h t => exact (Nat.not_lt_zero _ h).elim
  case neg φ h => exact not_congr (h cl ρ)
  case conj φ ψ a b | disj φ ψ a b | imp φ ψ a b | iff φ ψ a b =>
    first
    | exact and_congr (a cl.1 ρ) (b cl.2 ρ)
    | exact or_congr (a cl.1 ρ) (b cl.2 ρ)
    | exact imp_congr (a cl.1 ρ) (b cl.2 ρ)
    | exact iff_congr (a cl.1 ρ) (b cl.2 ρ)
  case existsE φ h =>
    constructor
    · rintro ⟨x,hx,yes⟩
      have eq : (fun i => ((ρ.push ⟨x,hx⟩).bound i).val) =
          Fin.cases x (fun i => (ρ.bound i).val) := funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨⟨x,hx⟩,(h cl (ρ.push ⟨x,hx⟩)).mp (eq.symm ▸ yes)⟩
    · rintro ⟨x,hx⟩
      have eq : (fun i => ((ρ.push x).bound i).val) =
          Fin.cases x.val (fun i => (ρ.bound i).val) := funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨x.val,x.property,eq ▸ (h cl (ρ.push x)).mpr hx⟩
  case forallE φ h =>
    constructor
    · intro yes x
      have eq : (fun i => ((ρ.push x).bound i).val) =
          Fin.cases x.val (fun i => (ρ.bound i).val) := funext (Fin.cases rfl (fun _ => rfl))
      exact (h cl (ρ.push x)).mp (eq.symm ▸ yes x.val x.property)
    · intro yes x hx
      have eq : (fun i => ((ρ.push ⟨x,hx⟩).bound i).val) =
          Fin.cases x (fun i => (ρ.bound i).val) := funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ (h cl (ρ.push ⟨x,hx⟩)).mpr (yes ⟨x,hx⟩)

include Z in
set_option maxHeartbeats 1600000 in
theorem gh_norm_reflect_actual_jensen {w S : M.Domain} {n : Nat}
    (hw : M.IsOmega w) (gen : ∀ x, La_d S x)
    (χ : Formula 1 n) (cl : χ.FreeClosed) (objects : List M.Domain) :
    ∃ β D, Ja_d S β D ∧ (∀ x ∈ objects, M.mem x D) ∧
      ∀ ρ : Env M n, (∀ i, M.mem (ρ.bound i) D) →
        (Formula.satisfies ρ χ ↔ St_d D χ ρ.bound) := by
  obtain ⟨z,hz,_⟩ := hw.1.1
  obtain ⟨P,cover⟩ := kp_finite_cover_l K (S :: z :: objects)
  let ψ := pure_raise_m (source_core_l χ)
  have pc : ψ.FreeClosed := pure_raise_closed_l _ (source_core_closed_l χ cl)
  obtain ⟨_,V,vV,_,pv,closed⟩ := ZF.lr_closed_layer_l J Z hw
    (ja_cut_queries_l ++ lr_queries_l ψ pc) P
  have tv := v_transitive_l J vV
  have sV := tv P pv S (cover S (by simp)).2
  have zV := tv P pv z (cover z (by simp)).2
  obtain ⟨β,D,lev,read⟩ := ja_cut_l S P₀ tv sV ⟨z,hz,zV⟩
    (fun q hq => closed q (List.mem_append_left _ hq))
  have eq : D = V := Z.1.eq_of_same_members _ _ (fun x => (read x).trans (and_iff_left (gen x)))
  subst V
  have ne : Nonempty {x // M.mem x D} := ⟨⟨z,zV⟩⟩
  have frag : Lr_step_d (lr_queries_l ψ pc) D D := fun q hq => closed q (List.mem_append_right _ hq)
  refine ⟨β,D,lev,fun x hx => tv P pv x (cover x (by simp [hx])).2,?_⟩
  intro ρ inside
  let η : Env (rt_model_l D ne) n := ⟨fun i => ⟨ρ.bound i,inside i⟩,fun _ => ⟨z,zV⟩⟩
  let outer : Env M (n+1) := ⟨Fin.cases D ρ.bound,fun _ => D⟩
  let args : Fin n → Term (n+1) := fun i => .bound i.succ
  have real : Formula.satisfies ρ ψ ↔ Formula.satisfies η χ :=
    (lr_reflect_core_l ψ pc frag ρ outer .newest args rfl (fun _ => rfl) inside).trans
    ((lr_rel_open_sat_l ψ outer args .newest).trans
      ((norm_lr_rt_core ne (source_core_l χ) (source_core_closed_l χ cl) η).trans (source_core_sat_l χ η)))
  have sat : Formula.satisfies ρ χ ↔ Formula.satisfies η χ :=
    (source_core_sat_l χ ρ).symm.trans ((pure_raise_sat_l (source_core_l χ) ρ).symm.trans real)
  refine sat.trans ⟨fun h => ⟨ne,η,fun _ => rfl,h⟩,?_⟩
  rintro ⟨ne',η',same,h⟩
  have en : ne' = ne := Subsingleton.elim _ _
  subst ne'
  exact (Formula.closed_env_l χ cl (funext (fun i => Subtype.ext (same i)))).mp h

#print axioms gh_norm_reflect_actual_jensen
end UltimateL.Intro.RankMarker
