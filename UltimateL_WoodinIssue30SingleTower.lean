import UltimateL_WoodinIssue30InternalTests

/-!
# Issue 30: one filter and one representative per condition suffice

No simultaneous correct tower is postulated. Given D, a representative
f on D and a stronger condition q, the comparison need only work for
one generic through q, at the single class [f]. In particular these
choices can depend on both q and f. An internal forced disagreement
would survive every such choice.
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


theorem issue30_fault_persists (z : M.Models ZF) {n : Nat} {φ : UnarySchema n}
    {a : Env M n} {Q T D ν : M.Domain} (O : Cond_order_d M Q T Q)
    (dq : M.mem D Q) (fault : Issue30Fault φ a Q T D ν) :
    ∃ q, M.mem q Q ∧ Entry_d M q D T ∧ ∀ (G : M.Domain → Prop), Generic_d M Q T Q G → G q →
      ∀ k : M.Domain → (extension_l M z Q T Q G).Domain,
        (∀ x, Gval_d M Q T Q G x (k x)) →
        ∀ y, Qval_d M Q T Q G ν y → ¬ φ.denote (image_env_l k a) y := by
  obtain ⟨q,p,hq,hp,qd,qp,t,checks,forced⟩ := fault
  refine ⟨q,hq,qd,fun G g gq => ?_⟩
  have gd := g.upward q D gq dq qd
  obtain ⟨j,jc,_,_⟩ := check_map_l O z g gd
  intro k kg y vy
  have eq : j = k := funext fun d => (gval_check_map_l O z g gd j jc _ _).mp (kg d)
  subst k
  have no := (forcing_closed_truth_l z O g (.neg φ.code.erase) φ.code.closed
    ((⟨t,a.free⟩ : Env M n).push ν) ((image_env_l j a).push y)
    (Fin.cases vy (fun i => jc _ _ (checks i)))).mp ⟨p,g.upward q p gq hp qp,forced⟩
  exact fun yes => (Formula.satisfies_neg_iff _ _).mp no ((UnarySchema.denote_iff φ _ _).mp yes)

def Issue30SingleTower {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  ∀ W Q T : M.Domain, V_d I δ W → Ct_carrier_d I w W Q →
  ∀ (ord : ∀ d e, Entry_d M d e T ↔ M.mem d Q ∧ M.mem e Q ∧ Ft_le_d d e)
    (D X f q : M.Domain), M.mem D Q → M.mem q Q →
  ∀ (_ : Entry_d M q D T) (un : M.IsUnionOf X D) (fn : Structure.IsSetFunction I f)
    (dom : Structure.IsDomainOf I D f),
    ∃ (G : M.Domain → Prop) (g : Generic_d M Q T Q G) (_ : G q) (gd : G D),
      let E := extension_l M Z Q T Q G
      let N := ft_structure_l Z ord g
      let x := ft_class_l Z ord g (⟨D,X,un,f,fn,dom,gd⟩ : Ft_rep_m I G)
      ∃ i : M.Domain → E.Domain, (∀ d, Gval_d M Q T Q G d (i d)) ∧
      ∃ π : N.Domain → E.Domain, (∀ d, Ct_copy_d C ord g i d (π d)) ∧
      ∃ η : Env N n, (∀ j, Ft_image_d Z ord g (a.bound j) (η.bound j)) ∧
      (Fn0_d (i w) (i w) (π x) → (φ.denote (image_env_l i a) (π x) ↔ φ.denote η x))

set_option maxHeartbeats 1400000 in
theorem issue30_single_no_fault {w δ : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (single : Issue30SingleTower C φ a w δ) : Issue30NoFault C φ a w δ := by
  rintro ⟨A,Q,T,D,ν,ex,⟨W,L,X,f,rank,carrier,order,dq,un,fn,sq,name⟩,fault⟩
  obtain ⟨q,hq,qd,fail⟩ := issue30_fault_persists Z (ct_order_l Z carrier order) dq fault
  obtain ⟨G,g,gq,gd,k,kg,π,cp,η,iv,point⟩ :=
    single W Q T rank carrier order D X f q dq hq qd un fn.1 fn.2.1
  let r : Ft_rep_m I G := ⟨D,X,un,f,fn.1,fn.2.1,gd⟩
  obtain ⟨A',ai,mem⟩ := ft_representative_member_l Z order g r fn
  obtain ⟨fx,yes⟩ := (issue30_image_exact C hw wd rank carrier order g k kg π cp
    ex ai (η:=η) iv (ft_class_l Z order g r)).mp mem
  have val := issue30_real_evaluation C hw wd rank carrier order g k kg π cp r sq name fx
  exact fail G g gq k kg _ val ((point fx).mpr yes)

theorem issue30_single_tower_internal {w δ : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (single : Issue30SingleTower C φ a w δ) :
    Formula.satisfies ((a.push w).push δ) (issue30Tower_m φ) := by
  have neg : Issue30SingleTower C (issue30Neg φ) a w δ := by
    intro W Q T rank carrier ord D X f q dq hq qd un fn dom
    obtain ⟨G,g,gq,gd,k,kg,π,cp,η,iv,point⟩ :=
      single W Q T rank carrier ord D X f q dq hq qd un fn dom
    exact ⟨G,g,gq,gd,k,kg,π,cp,η,iv,fun fx => (issue30Neg_denote φ _ _).trans
      ((not_congr (point fx)).trans (issue30Neg_denote φ _ _).symm)⟩
  exact (Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(issue30NoFault_sat_l C _ _ _ _).mpr (issue30_single_no_fault C hw wd φ a single),
      (issue30NoFault_sat_l C _ _ _ _).mpr (issue30_single_no_fault C hw wd _ a neg)⟩

theorem issue30_single_tower_iff {w R δ : M.Domain} (space : Baire_d I w R)
    (wd : Woodin_d I δ) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Issue30SingleTower C φ a w δ ↔ Issue30TowerTest C φ a w δ := by
  refine ⟨fun h => issue30Tower_sound C space wd φ a
    (issue30_single_tower_internal C space.1 wd φ a h),fun tower => ?_⟩
  intro W Q T rank carrier ord D X f q dq hq qd un fn dom
  have O := ct_order_l Z carrier ord
  obtain ⟨u,onto⟩ := count
  obtain ⟨G,g,gq⟩ := internal_generic_l O u onto hq
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hq))
  have gd := g.upward q D gq dq qd
  obtain ⟨k,kc,kf,ki⟩ := check_map_l O Z g gd
  have kg d := (gval_check_map_l O Z g gd k kc d _).mpr rfl
  obtain ⟨π,_,_,cp,_⟩ := ct_reals_l C space.1 wd rank carrier ord g k ki kf kg
  obtain ⟨v,iv⟩ := Classical.axiomOfChoice (fun j => ft_image_total_l Z ord g (a.bound j))
  obtain ⟨v₀,_⟩ := ft_image_total_l Z ord g w
  let η : Env (ft_structure_l Z ord g) n := ⟨v,fun _ => v₀⟩
  exact ⟨G,g,gq,gd,k,kg,π,cp,η,iv,tower W Q T rank carrier ord G g k kg π cp η iv _⟩

#print axioms issue30_fault_persists
#print axioms issue30_single_tower_internal
#print axioms issue30_single_tower_iff
end UltimateL.Intro.WeakCollapse
