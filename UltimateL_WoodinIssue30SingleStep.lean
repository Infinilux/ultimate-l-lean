import UltimateL_WoodinIssue30SingleTower

/-!
# Issue 30: localize both forcing steps to a single real name

The first comparison filter may depend on the (possibly new) real's
name and any prescribed condition. In that extension it suffices to
find one successful second filter through each condition of each
appropriate forcing. No global pair of generics is needed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


def Issue30SingleStep {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  ∀ P V : M.Domain, (∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I P μ) →
    ∀ (O : Cond_order_d M P V P) (ν p : M.Domain), Name_d M P ν → M.mem p P →
    ∃ (H : M.Domain → Prop) (g : Generic_d M P V P H) (_ : H p),
      let F := extension_l M Z P V P H
      let ZF₀ := preserves_zf_l O Z g
      ∃ k : M.Domain → F.Domain, (∀ d, Gval_d M P V P H d (k d)) ∧
      ∃ y : F.Domain, Qval_d M P V P H ν y ∧
        (Fn0_d (k w) (k w) y →
        ∀ D U : F.Domain, F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) D (k δ) →
        Cond_order_d F D U D → ∀ q, F.mem q D →
        ∃ L : F.Domain → Prop, Generic_d F D U D L ∧ L q ∧
        ∃ j : F.Domain → (extension_l F ZF₀ D U D L).Domain, (∀ d, Gval_d F D U D L d (j d)) ∧
          (φ.denote (image_env_l k a) y ↔ φ.denote (image_env_l j (image_env_l k a)) (j y)))

private def inputRow (n : Nat) : Fin (n+1) → Term (n+3) :=
  Fin.cases .newest (fun i => .bound ⟨i.val+3,by omega⟩)
private def secondRow (n : Nat) : Fin (n+2) → Term (n+3) :=
  Fin.cases (.bound 1) (inputRow n)

/-- Negative test at one mixed name (not a checked old real). -/
private noncomputable def noChange {n : Nat} (φ : UnarySchema n) : UnarySchema (n+2) := by
  let ψ : Formula 1 (n+3) := .neg (.conj (fn0_m (.bound 2) (.bound 2) .newest)
    (.conj (φ.code.erase.bind (inputRow n))
      ((issue30Small_m (.neg φ.code.erase)).bind (secondRow n))))
  have row : ∀ i, (inputRow n i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have row' : ∀ i, (secondRow n i).freeSupport = [] := Fin.cases rfl row
  exact ⟨Definitional.ClosedFormula.of_open ψ
    ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ row _).mpr φ.code.closed,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ row' _).mpr
        (issue30Small_closed (φ:=.neg φ.code.erase) φ.code.closed)⟩⟩

private theorem noChange_iff (z : M.Models ZF) {n : Nat}
    (φ : UnarySchema n) (a : Env M n) (w δ y : M.Domain) :
    (noChange φ).denote ((a.push w).push δ) y ↔
      ¬ (Fn0_d w w y ∧ φ.denote a y ∧
        Formula.satisfies ((a.push y).push δ) (issue30Small_m (.neg φ.code.erase))) := by
  simp only [noChange, schema_eval, Formula.satisfies_conj_iff, fn0_sat_l z.1,
    Formula.satisfies_neg_iff, Formula.satisfies_bind]
  let r := ((a.push w).push δ).push y
  have h : Definitional.Env.substitute r (inputRow n) = a.push y := by
    cases a
    exact congrArg (fun f => (⟨f,r.free⟩ : Env M _)) (funext (Fin.cases rfl (fun _ => rfl)))
  have h' : Definitional.Env.substitute r (secondRow n) = (a.push y).push δ := by
    cases a
    exact congrArg (fun f => (⟨f,r.free⟩ : Env M _))
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  rw [show (Definitional.Env.substitute (((a.push w).push δ).push y) (inputRow n)) = _ from h,
    show (Definitional.Env.substitute (((a.push w).push δ).push y) (secondRow n)) = _ from h']
  rfl

set_option maxHeartbeats 1050000 in
theorem issue30_single_preserves {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ : M.Domain} (single : Issue30SingleStep C φ a w δ) :
    ∀ P V : M.Domain, (∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I P μ) →
    ∀ (O : Cond_order_d M P V P) (H : M.Domain → Prop) (g : Generic_d M P V P H),
      let F := extension_l M Z P V P H
      let ZF₀ := preserves_zf_l O Z g
      ∀ k : M.Domain → F.Domain, (∀ d, Gval_d M P V P H d (k d)) →
      ∀ D U : F.Domain, F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) D (k δ) →
      Cond_order_d F D U D → ∀ L : F.Domain → Prop, Generic_d F D U D L →
      ∀ j : F.Domain → (extension_l F ZF₀ D U D L).Domain, (∀ d, Gval_d F D U D L d (j d)) →
      ∀ y, Fn0_d (k w) (k w) y →
        φ.denote (image_env_l k a) y → φ.denote (image_env_l j (image_env_l k a)) (j y) := by
  intro P V small O H g F ZF₀ k kg D U size ord L l j jg y fy pos
  apply Classical.byContradiction
  intro neg
  obtain ⟨q,hq,forced⟩ := (issue30_checked_at ZF₀ ord (.neg φ.code.erase)
    φ.code.closed ((image_env_l k a).push y) l j jg).mpr (by
      rw [image_env_push_l,Formula.satisfies_neg_iff]
      exact fun h => neg ((UnarySchema.denote_iff φ _ _).mpr h))
  obtain ⟨ν,nν,vy⟩ := value_name_l y
  obtain ⟨b,gb⟩ := g.inhabited
  have fail : ¬ (noChange φ).denote (image_env_l k ((a.push w).push δ)) y := by
    rw [image_env_push_l,image_env_push_l,noChange_iff ZF₀]
    exact fun no => no ⟨fy,pos,(issue30Small_sat_l ZF₀ (.neg φ.code.erase) φ.code.closed
      _ _).mpr ⟨D,U,size,ord,q,forced⟩⟩
  have fault := issue30_fault_at Z (noChange φ) _ O g gb k kg vy fail
  obtain ⟨p,hp,_,bad⟩ := issue30_fault_persists Z O (g.proper _ gb).1 fault
  obtain ⟨H',g',hp',k',kg',y',vy',good⟩ := single P V small O ν p nν hp
  have bad' := bad H' g' hp' k' kg' y' vy'
  have Z' := preserves_zf_l O Z g'
  rw [image_env_push_l,image_env_push_l,noChange_iff Z'] at bad'
  obtain ⟨fy',pos',no⟩ := Classical.not_not.mp bad'
  obtain ⟨D',U',size',ord',q',force'⟩ :=
    (issue30Small_sat_l Z' (.neg φ.code.erase) φ.code.closed _ _).mp no
  obtain ⟨L',l',hq',j',jg',hit⟩ := good fy' D' U' size' ord' q' force'.1
  have h := (issue30_checked_at Z' ord' (.neg φ.code.erase) φ.code.closed
    ((image_env_l k' a).push y') l' j' jg').mp ⟨q',hq',force'⟩
  rw [image_env_push_l,Formula.satisfies_neg_iff] at h
  exact h ((UnarySchema.denote_iff φ _ _).mp (hit.mp pos'))


theorem issue30_single_stable {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ : M.Domain} (single : Issue30SingleStep C φ a w δ) :
    Issue30TwoStep C φ a w δ := by
  have sn : Issue30SingleStep C (issue30Neg φ) a w δ := by
    intro P V small O ν p nν hp
    obtain ⟨H,g,gh,k,kg,y,vy,good⟩ := single P V small O ν p nν hp
    refine ⟨H,g,gh,k,kg,y,vy,fun fy D U size ord q hq => ?_⟩
    obtain ⟨L,l,gq,j,jg,hit⟩ := good fy D U size ord q hq
    exact ⟨L,l,gq,j,jg,(issue30Neg_denote φ _ _).trans
      ((not_congr hit).trans (issue30Neg_denote φ _ _).symm)⟩
  intro P V small O H g F ZF₀ k kg D U size ord L l j jg y fy
  refine ⟨issue30_single_preserves C single P V small O H g k kg D U size ord L l j jg y fy,
    fun pos => Classical.byContradiction fun neg => ?_⟩
  exact (issue30Neg_denote φ _ _).mp
    (issue30_single_preserves C sn P V small O H g k kg D U size ord L l j jg y fy
      ((issue30Neg_denote φ _ _).mpr neg)) pos

theorem issue30_single_step_iff {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (w δ : M.Domain) (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Issue30SingleStep C φ a w δ ↔ Issue30TwoStep C φ a w δ := by
  refine ⟨issue30_single_stable C,fun stable => ?_⟩
  intro P V small O ν p nν hp
  obtain ⟨u,onto⟩ := count
  obtain ⟨H,g,gp⟩ := internal_generic_l O u onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  obtain ⟨k,kc,_,_⟩ := check_map_l O Z g gp
  have kg d := (gval_check_map_l O Z g gp k kc d _).mpr rfl
  obtain ⟨y,vy⟩ := name_value_l (R:=V) (z:=P) (U:=H) nν
  refine ⟨H,g,gp,k,kg,y,vy,fun fy D U size ord q hq => ?_⟩
  have Z' := preserves_zf_l O Z g
  obtain ⟨v,sur⟩ := extension_countable_l Z (B:=P) (R:=V) (z:=P) (G:=H) u onto
  obtain ⟨L,l,gq⟩ := internal_generic_l ord v sur hq
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z') D (eq ▸ hq))
  obtain ⟨j,jc,_,_⟩ := check_map_l ord Z' l gq
  have jg d := (gval_check_map_l ord Z' l gq j jc d _).mpr rfl
  exact ⟨L,l,gq,j,jg,stable P V small O H g k kg D U size ord L l j jg y fy⟩

#print axioms issue30_single_preserves
#print axioms issue30_single_stable
#print axioms issue30_single_step_iff
end UltimateL.Intro.WeakCollapse
