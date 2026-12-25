import UltimateL_WoodinIssue30MixedFault

/-!
# Issue 30: a first-order one-sided tower test

A failure consists of a sign set A for the original formula, a tower
at δ, one domain D and a representative on D valued in A, and one
condition compatible with D forcing the wrong answer on its real name.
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


set_predicate Issue30Rep / issue30Rep_m (w δ A Q T D ν) in M using C, I, Z.1 :=
  ⟪∃ W L X f, v_sat_l(δ,W) ∧
    (∀ d, d ∈ Q ↔ Ct_cond_d(w,W,d)) ∧
    (∀ d e, entry_sat_l(d,e,T) ↔ d ∈ Q ∧ e ∈ Q ∧ Ft_le_d(d,e)) ∧
    D ∈ Q ∧ Formula.satisfies_isUnion_iff(X,D) ∧ Formula.satisfies_isFunctionFromTo_iff(f,D,A) ∧
    Formula.satisfies_isCartesianProduct_iff(L,w,w) ∧ Issue30Name(Q,D,L,X,f,ν)⟫

def Issue30NoFault {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  ¬ ∃ A Q T D ν, Issue30Exact φ a w A ∧ Issue30Rep C w δ A Q T D ν ∧
    Issue30Fault φ a Q T D ν

private def issue30ExactRow (n : Nat) : Fin (n+2) → Term (n+7) :=
  Fin.cases (.bound 6) (Fin.cases (.bound 4) (fun i => .bound ⟨i.val+7,by omega⟩))
private def issue30FaultRow (n : Nat) : Fin (n+4) → Term (n+7) :=
  Fin.cases .newest (Fin.cases (.bound 1) (Fin.cases (.bound 2) (Fin.cases (.bound 3)
    (fun i => .bound ⟨i.val+7,by omega⟩))))

noncomputable def issue30NoFault_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  .neg (.existsE (.existsE (.existsE (.existsE (.existsE
    (.conj ((issue30Exact_m φ).bind (issue30ExactRow n))
      (.conj (issue30Rep_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
        ((issue30Fault_m φ).bind (issue30FaultRow n)))))))))

theorem issue30NoFault_closed {n : Nat} (φ : UnarySchema n) :
    (issue30NoFault_m φ).FreeClosed := by
  have e : ∀ i, (issue30ExactRow n i).freeSupport = [] :=
    Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
  have f : ∀ i, (issue30FaultRow n i).freeSupport = [] :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  exact ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ e _).mpr (issue30Exact_closed φ),
    issue30Rep_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ f _).mpr (issue30Fault_closed φ)⟩

theorem issue30NoFault_sat_l {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) :
    Formula.satisfies ((a.push w).push δ) (issue30NoFault_m φ) ↔
      Issue30NoFault C φ a w δ := by
  simp only [issue30NoFault_m, Issue30NoFault, Formula.satisfies_neg_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_bind, issue30Rep_sat_l C]
  refine not_congr (exists_congr fun A => exists_congr fun Q => exists_congr fun T =>
    exists_congr fun D => exists_congr fun ν => ?_)
  refine and_congr (Iff.trans ?_ (issue30Exact_sat_l Z φ a w A))
    (and_congr Iff.rfl (Iff.trans ?_ (issue30Fault_sat_l Z φ a Q T D ν)))
  · exact Formula.closed_env_l _ (issue30Exact_closed φ)
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  · exact Formula.closed_env_l _ (issue30Fault_closed φ)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))

noncomputable def issue30Neg {n : Nat} (φ : UnarySchema n) : UnarySchema n :=
  ⟨Definitional.ClosedFormula.of_open (.neg φ.code.erase) φ.code.closed⟩

theorem issue30Neg_denote {n : Nat} (φ : UnarySchema n) (a : Env M n) (x : M.Domain) :
    (issue30Neg φ).denote a x ↔ ¬ φ.denote a x :=
  by simp only [issue30Neg, schema_eval, Formula.satisfies_neg_iff]

theorem issue30_exact_set {w R : M.Domain} (space : Baire_d I w R)
    {n : Nat} (φ : UnarySchema n) (a : Env M n) :
    ∃ A, Issue30Exact φ a w A := by
  obtain ⟨A,read⟩ := ZF.separation_exists_d Z φ a R
  refine ⟨A,fun x => (read x).trans (and_congr ((space.2 x).trans ?_) Iff.rfl)⟩
  exact ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩

set_option maxHeartbeats 950000 in
theorem issue30_positive_real {w R δ W Q T : M.Domain} (space : Baire_d I w R)
    (wd : Woodin_d I δ) {n : Nat} {φ : UnarySchema n} {a : Env M n}
    (sound : Issue30NoFault C φ a w δ)
    (rank : V_d I δ W) (carrier : Ct_carrier_d I w W Q)
    (order : ∀ d e, Entry_d M d e T ↔ M.mem d Q ∧ M.mem e Q ∧ Ft_le_d d e)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G) :
    let N := ft_structure_l Z order g
    let E := extension_l M Z Q T Q G
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M Q T Q G d (k d)) →
    ∀ π : N.Domain → E.Domain, (∀ d, Ct_copy_d C order g k d (π d)) →
    ∀ η : Env N n, (∀ j, Ft_image_d Z order g (a.bound j) (η.bound j)) →
    ∀ x, Fn0_d (k w) (k w) (π x) →
      φ.denote η x → φ.denote (image_env_l k a) (π x) := by
  intro N E k kg π cp η iv x fx yes
  apply Classical.byContradiction
  intro fail
  obtain ⟨A,ex⟩ := issue30_exact_set C space φ a
  obtain ⟨A',ai⟩ := ft_image_total_l Z order g A
  have mem := (issue30_image_exact C space.1 wd rank carrier order g k kg π cp ex ai
    (η:=η) iv x).mpr ⟨fx,yes⟩
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order g ai mem
  subst x
  obtain ⟨L,sq⟩ := ZF.exists_cartesianProduct Z I w w
  have dq := (g.proper r.condition r.generic).1
  obtain ⟨ν,name⟩ := issue30_tower_name C dq L r.support r.graph
  have val := issue30_real_evaluation C space.1 wd rank carrier order g k kg π cp r sq name fx
  exact sound ⟨A,Q,T,r.condition,ν,ex,⟨W,L,r.support,r.graph,rank,carrier,order,dq,
    r.union,fn,sq,name⟩,issue30_fault_at Z φ a (ct_order_l Z carrier order) g r.generic k kg val fail⟩

noncomputable def issue30Tower_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  .conj (issue30NoFault_m φ) (issue30NoFault_m (issue30Neg φ))

theorem issue30Tower_closed {n : Nat} (φ : UnarySchema n) :
    (issue30Tower_m φ).FreeClosed :=
  ⟨issue30NoFault_closed _,issue30NoFault_closed _⟩

theorem issue30Tower_sound {w R δ : M.Domain} (space : Baire_d I w R)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (proof : Formula.satisfies ((a.push w).push δ) (issue30Tower_m φ)) :
    Issue30TowerTest C φ a w δ := by
  obtain ⟨pos,neg⟩ := (Formula.satisfies_conj_iff _ _ _).mp proof
  have yes := (issue30NoFault_sat_l C φ a w δ).mp pos
  have no := (issue30NoFault_sat_l C (issue30Neg φ) a w δ).mp neg
  intro W Q T rank carrier ord G g E N k kg π cp η iv x fx
  constructor
  · intro h
    apply Classical.byContradiction
    intro fail
    have contra := issue30_positive_real C space wd no rank carrier ord g k kg π cp η iv x fx
      ((issue30Neg_denote φ η x).mpr fail)
    exact (issue30Neg_denote φ _ _).mp contra h
  · exact issue30_positive_real C space wd yes rank carrier ord g k kg π cp η iv x fx

set_option maxHeartbeats 1400000 in
theorem issue30NoFault_complete {w δ : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (tower : Issue30TowerTest C φ a w δ) : Issue30NoFault C φ a w δ := by
  rintro ⟨A,Q,T,D,ν,ex,⟨W,L,X,f,rank,carrier,order,dq,un,fn,sq,name⟩,fault⟩
  have O := ct_order_l Z carrier order
  obtain ⟨G,g,gd,k,kg,ki,kf,fail⟩ := issue30_fault_filter Z O count dq fault
  obtain ⟨π,_,_,cp,_⟩ := ct_reals_l C hw wd rank carrier order g k ki kf kg
  let r : Ft_rep_m I G := ⟨D,X,un,f,fn.1,fn.2.1,gd⟩
  obtain ⟨A',ai,mem⟩ := ft_representative_member_l Z order g r fn
  let N := ft_structure_l Z order g
  obtain ⟨v,iv⟩ := Classical.axiomOfChoice
    (fun j => ft_image_total_l Z order g (a.bound j))
  let η : Env N n := ⟨v,fun _ => A'⟩
  obtain ⟨fx,yes⟩ := (issue30_image_exact C hw wd rank carrier order g k kg π cp
    ex ai (η:=η) iv (ft_class_l Z order g r)).mp mem
  have val := issue30_real_evaluation C hw wd rank carrier order g k kg π cp r sq name fx
  exact fail _ val ((tower W Q T rank carrier order G g k kg π cp η iv _ fx).mpr yes)

theorem issue30Tower_sat_l {w R δ : M.Domain} (space : Baire_d I w R)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Formula.satisfies ((a.push w).push δ) (issue30Tower_m φ) ↔
      Issue30TowerTest C φ a w δ := by
  refine ⟨issue30Tower_sound C space wd φ a,fun tower => ?_⟩
  have neg : Issue30TowerTest C (issue30Neg φ) a w δ := by
    intro W Q T rank carrier ord G g E N k kg π cp η iv x fx
    exact (issue30Neg_denote φ _ _).trans
      ((not_congr (tower W Q T rank carrier ord G g k kg π cp η iv x fx)).trans
        (issue30Neg_denote φ _ _).symm)
  exact (Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(issue30NoFault_sat_l C _ _ _ _).mpr (issue30NoFault_complete C space.1 wd φ a count tower),
      (issue30NoFault_sat_l C _ _ _ _).mpr (issue30NoFault_complete C space.1 wd _ a count neg)⟩

#print axioms issue30Tower_sat_l
#print axioms issue30NoFault_sat_l
#print axioms issue30_positive_real
#print axioms issue30Tower_sound
end UltimateL.Intro.WeakCollapse
