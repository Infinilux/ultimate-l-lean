import YesMetaZFC.Model.Forcing.Closed.Syntax
import YesMetaZFC.SetTheory.TransitiveClosureImage
import YesMetaZFC.Model.Forcing.Truth.Isomorphism
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.TwoStep.ComposeExtension
import YesMetaZFC.SetTheory.Stationary.CountableSharpGenericHull

/-!
# Poveda §3.2–3.3: universally Baire sets via complementing trees

This file uses internal finite sequences and the model's own ω throughout.
`TreeUB` is the forcing/tree criterion. Identification of that criterion
with the topological definition is the separate Feng–Magidor–Woodin theorem.
We encode forced *coverage* and derive disjointness using the synchronous
product rank, including on new reals. No common pair for all forcings is used.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u v
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Trees on ω × H for ordinal H, with a separate pair for each forcing. -/
set_predicate TreeUB / treeUB_m (w A) in M using Z, Z.1, I, (ZF.modelsKP Z) satisfies treeUB_sat_l :=
  ⟪∀ P Q, cond_order_sat_l(P,Q,P) → ∃ H Y F T S,
    KP.ord0_sat_l(H) ∧ Formula.satisfies_isCartesianProduct_iff(Y,w,H) ∧
    fseq_space_sat_l(w,Y,F) ∧ tree_sat_l(F,T) ∧ tree_sat_l(F,S) ∧
    (∀ x, fn0_sat_l(w,w,x) →
      (tp_projection_sat_l(w,w,Y,F,T,x) ↔ x ∈ A) ∧
      (tp_projection_sat_l(w,w,Y,F,S,x) ↔ x ∉ A)) ∧
    cr_force_cover_sat_l(P,Q,w,Y,F,T,S)⟫

/-- The collection statement needed for the forward inclusion. -/
set_predicate Phi / phi_m (w R Γ) in M using Z satisfies phi_sat_l :=
  ⟪∀ A ∈ Γ, A ⊆ R ∧ treeUB_sat_l(w,A)⟫

/-- The whole collection in a given model. -/
set_predicate Gamma / gamma_m (w R Γ) in M using Z satisfies gamma_sat_l :=
  ⟪∀ A, A ∈ Γ ↔ A ⊆ R ∧ treeUB_sat_l(w,A)⟫

set_predicate Kept / kept_m (a:3) bound in M using Z, Z.1, I satisfies kept_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) → phi_sat_l(a[0] ,a[1] ,a[2])⟫

set_predicate Data / data_m (a:10) bound in M using Z, Z.1, I satisfies data_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) ∧ phi_sat_l(a[0] ,a[1] ,a[2]) ∧
    check_sat_l(a[3] ,a[0] ,a[4]) ∧ check_sat_l(a[3] ,a[1] ,a[5]) ∧
    check_sat_l(a[3] ,a[2] ,a[6])⟫

end Syntax

section Projection
variable (CM : M.Models ZFC) {N : Structure.{v}} (ZN : N.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include ei ef

/-- Claim 3.3.1. The old sections are absolute by the upstream section-rank
theorem. Only the last reduction to an old section uses no new reals. -/
theorem old_projections {w R A H Y F T S : M.Domain}
    (reals : Baire_d I w R) (same : Baire_d J (e w) (e R))
    (alphabet : M.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (left : Tree_d F T) (right : Tree_d F S)
    (pair : ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
      (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A)) :
    ∀ x, Fn0_d (e w) (e w) x →
      (Tp_projection_d J (e w) (e w) (e Y) (e F) (e T) x ↔ N.mem x (e A)) ∧
      (Tp_projection_d J (e w) (e w) (e Y) (e F) (e S) x ↔ ¬ N.mem x (e A)) := by
  intro y fy
  have yr := (same.2 y).mpr (fn0_function_l (ZF.modelsKP ZN) fy)
  obtain ⟨x, xr, rfl⟩ := (ef R y).mp yr
  have fx := (reals.2 x).mp xr
  have ground := pair x (fn0_of_function_l (ZF.modelsKP Z) fx)
  have abs {U : M.Domain} (tree : Tree_d F U) :
      Tp_projection_d J (e w) (e w) (e Y) (e F) (e U) (e x) ↔
        Tp_projection_d I w w Y F U x :=
    ⟨tp_projection_reflect_l Z ZN e ei ef reals.1 same.1
       (ZFC.dc_l I CM reals.1) alphabet words tree fx,
     Tp_projection_d.image_l Z ZN e ei ef alphabet⟩
  have mem : N.mem (e x) (e A) ↔ M.mem x A := image_member_l e ei ef
  exact ⟨(abs left).trans (ground.1.trans mem.symm),
    (abs right).trans (ground.2.trans (not_congr mem.symm))⟩

/-- Claim 3.3.2, disjointness half. This also holds in extensions *adding*
reals: section-by-section agreement alone would not suffice here. -/
theorem disjoint_in_outer {w A H Y F T S : M.Domain}
    (hw : M.IsOmega w) (alphabet : M.IsCartesianProduct I Y w H)
    (words : Fseq_space_d I w Y F) (left : Tree_d F T) (right : Tree_d F S)
    (pair : ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
      (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A)) :
    ∀ x, Tp_projection_d J (e w) (e w) (e Y) (e F) (e T) x →
      ¬ Tp_projection_d J (e w) (e w) (e Y) (e F) (e S) x := by
  have hw' := image_omega_kp_l e ei ef Z (ZF.modelsKP ZN) hw
  refine tp_disjoint_image_l Z ZN e ei ef hw hw' (ZFC.dc_l I CM hw)
    alphabet alphabet words words left right ?_
  intro x hx hy
  have fx : M.IsSetFunctionFromTo I x w w := by
    obtain ⟨_, _, _, proj⟩ := hx
    exact proj.1
  have eq := pair x (fn0_of_function_l (ZF.modelsKP Z) fx)
  exact eq.2.mp hy (eq.1.mp hx)

end Projection

section TwoStep
variable (Z : M.Models ZF)

/-- Force a closed formula with checked parameters, below every positive
condition. The fifth argument is the entire parameter row. -/
noncomputable def ForcesChecked {M : Structure.{u}} (P Q : M.Domain)
    {n : Nat} (φ : Formula 1 n) (a : Fin n → M.Domain) : Prop :=
  ∀ b, M.mem b P → b ≠ P → ∃ τ : Fin n → M.Domain,
    (∀ i, Check_d M b (a i) (τ i)) ∧ Forces_d M P Q P φ ⟨τ,fun _ => b⟩ b

theorem checked_truth {P Q : M.Domain} (O : Cond_order_d M P Q P)
    {G} (g : Generic_d M P Q P G)
    {n : Nat} {φ : Formula 1 n} (closed : φ.FreeClosed)
    {a : Fin n → M.Domain} (force : ForcesChecked P Q φ a)
    (j : M.Domain → (extension_l M Z P Q P G).Domain)
    (ground : ∀ a, Gval_d M P Q P G a (j a)) (r : M.Domain) :
    Formula.satisfies (⟨fun i => j (a i), fun _ => j r⟩ :
      Env (extension_l M Z P Q P G) n) φ := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨τ,hτ,forces⟩ := force b (g.proper b hb).1 (g.proper b hb).2
  let η : Env (extension_l M Z P Q P G) n := ⟨fun i => j (a i), fun _ => j r⟩
  have values (i : Fin n) : Qval_d M P Q P G (τ i) (j (a i)) := by
    obtain ⟨v,hv⟩ := name_value_l (R := Q) (z := P) (U := G)
      (check_name_l M (check_range_l M Z) (g.proper b hb).1 (hτ i))
    exact ((ground _).unique_l O Z g ⟨b,τ i,hb,hτ i,hv⟩).symm ▸ hv
  exact (forcing_closed_truth_l Z O g φ closed ⟨τ,fun _ => b⟩ η values).mp ⟨b,hb,forces⟩

private theorem checked_of_truth {P Q : M.Domain} (O : Cond_order_d M P Q P)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {n : Nat} {φ : Formula 1 n} (closed : φ.FreeClosed)
    {a : Fin n → M.Domain} (r : M.Domain)
    (truth : ∀ G, Generic_d M P Q P G →
      ∀ k : M.Domain → (extension_l M Z P Q P G).Domain,
      (∀ x, Gval_d M P Q P G x (k x)) →
      Formula.satisfies (⟨fun i => k (a i),fun _ => k r⟩ :
        Env (extension_l M Z P Q P G) n) φ) :
    ForcesChecked P Q φ a := by
  intro b hb ne
  obtain ⟨τ,hτ⟩ := Classical.axiomOfChoice (fun i : Fin n =>
    (zf_check_l M Z hb (a i)).imp fun _ h => h.1)
  have names i : Name_d M P (τ i) := check_name_l M (check_range_l M Z) hb (hτ i)
  refine ⟨τ,hτ,forces_countable_l O Z enum onto φ closed ⟨τ,fun _ => b⟩ names hb ne ?_⟩
  intro G g gb η vals
  obtain ⟨k,ck,_,_⟩ := check_map_l O Z g gb
  have ground x := (gval_check_map_l O Z g gb k ck x (k x)).mpr rfl
  have same i : k (a i) = η.bound i :=
    (ground _).unique_l O Z g ⟨b,τ i,gb,hτ i,vals i⟩
  exact (Formula.closed_env_l φ closed (funext same)).mp (truth G g k ground)

variable {B U z : M.Domain} (O : Cond_order_d M B U z) {G} (g : Generic_d M B U z G)
local_alias "E" => extension_l M Z B U z G
local_alias "ZE" => preserves_zf_l O Z g
include O g

/-- The iterated poset is chosen *before* the formula and parameters.
In particular it is independent of the tree pair and of the second generic.
This is the two-step forcing part of Claim 3.3.2. -/
theorem iteration_transfer
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {b} (gb : G b) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M b a t → Qval_d M B U z G t (j a))
    {P Q} (order : Cond_order_d E P Q P) :
    ∃ C S, Cond_order_d M C S C ∧
      ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed →
      ∀ a : Fin n → M.Domain, ForcesChecked C S φ a →
        ForcesChecked P Q φ (fun i => j (a i)) := by
  obtain ⟨A,nA,vA⟩ := value_name_l P
  obtain ⟨D,nD,vD⟩ := value_name_l Q
  let pre : Formula 1 2 := preord_m (.bound 0) (.bound 1)
  have closed : pre.FreeClosed := preord_m_freeClosed _ _ rfl rfl
  have yes := (preord_sat_l ZE.1 (ord_env_l E P Q) (.bound 0) (.bound 1)).mpr
    ⟨order.refl,order.trans⟩
  obtain ⟨p,hp,force⟩ := (forcing_closed_truth_l Z O g pre closed (ord_env_l M A D)
    (ord_env_l E P Q) (Fin.cases vA (Fin.cases vD (fun i => i.elim0)))).mpr yes
  obtain ⟨_,C,S,_,step,ord⟩ := two_step_l O Z nA nD (g.proper p hp).1 force
  obtain ⟨enum',onto'⟩ := extension_countable_l (B := B) (R := U) (z := z) (G := G) Z enum onto
  refine ⟨C,S,ord,?_⟩
  intro n φ cl a cov
  apply checked_of_truth ZE order enum' onto' cl (j b)
  intro H h k kg
  have comp := (two_step_compose_l O Z g step ord hp vA vD h).1
  obtain ⟨f,values,mem,inj,surj⟩ := two_step_iso_l O Z g step ord vA vD
    (fun _ _ _ _ => Iff.rfl) order h hp
  have iso : Miso_over_d (extension_l M Z C S C (Compose_generic_d M B U z C G H))
      (extension_l E ZE P Q P H) (Gval_d M C S C (Compose_generic_d M B U z C G H))
      (fun x => Gval_d E P Q P H (j x)) :=
    ⟨f,mem,inj,surj,curry_ground_l O Z g step order h comp f values inj gb j ck⟩
  obtain ⟨p',hp'⟩ := comp.inhabited
  obtain ⟨l,cl',_,_⟩ := check_map_l ord Z comp hp'
  have lg x := (gval_check_map_l ord Z comp hp' l cl' x (l x)).mpr rfl
  exact (iso.formula_l l (fun x => k (j x)) lg (fun x => kg (j x))
    (fun _ _ _ v v' => v.unique_l order ZE h v') φ a b).mp
      (checked_truth Z ord comp cl cov l lg b)

end TwoStep

section Preservation
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {B U z : M.Domain} (O : Cond_order_d M B U z)
variable {G} (g : Generic_d M B U z G)
local_alias "E" => extension_l M Z B U z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- Auxiliary countable case used only by the internal forcing criterion. -/
private theorem countable_preservation
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {b} (gb : G b) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M b a t → Qval_d M B U z G t (j a))
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {w R Γ} (reals : Baire_d I w R) (good : Phi Z w R Γ)
    (same : Baire_d J (j w) (j R)) : Phi ZE (j w) (j R) (j Γ) := by
  intro X hX
  obtain ⟨A,hA,rfl⟩ := (jf Γ X).mp hX
  obtain ⟨sub,ub⟩ := good A hA
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (jf A y).mp hy
    exact (jf R _).mpr ⟨x,sub x hx,rfl⟩
  intro P Q order
  obtain ⟨C,D,ord,transfer⟩ := iteration_transfer Z O g enum onto gb j ck order
  obtain ⟨H,Y,F,T,S,oh,alpha,words,left,right,pair,cov⟩ := ub C D ord
  refine ⟨j H,j Y,j F,j T,j S,(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZE) j ji jf).mp oh,
    image_product_l j ji jf alpha,image_fseq_l Z ZE j ji jf reals.1 same.1 words,
    image_tree_l j ji jf left,image_tree_l j ji jf right,
    old_projections CM ZE j ji jf reals same alpha words left right pair,?_⟩
  have tr := transfer cr_tree_total_m cr_tree_total_m_freeClosed
    (fun i => [w,Y,F,T,S].get i) cov
  have args : (fun i : Fin 5 => j ([w,Y,F,T,S].get i)) =
      (fun i : Fin 5 => [j w,j Y,j F,j T,j S].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))))
  rw [args] at tr
  exact tr

include O in
/-- For *arbitrary* ZFC models: every positive condition forces preservation
conditional on the original set of reals still being the whole Baire space.
Countability is discharged by reflection of the finite input formula. -/
theorem forces_kept {w R Γ} (reals : Baire_d I w R) (good : Phi Z w R Γ)
    {b} (hb : M.mem b B) (ne : b ≠ z) {t₀ t₁ t₂}
    (cw : Check_d M b w t₀) (cr : Check_d M b R t₁) (cg : Check_d M b Γ t₂) :
    Forces_d M B U z kept_m ⟨fun i => [t₀,t₁,t₂].get i, fun _ => b⟩ b := by
  let ρ : Env M 10 := ⟨fun i => [w,R,Γ,b,t₀,t₁,t₂,B,U,z].get i, fun _ => b⟩
  have data : Formula.satisfies ρ data_m :=
    (data_sat_l Z ρ).mpr ⟨reals,good,cw,cr,cg⟩
  let names : Fin 3 → Term 10 := fun i => .bound ([4,5,6].get i)
  have named (i : Fin 3) : Name_d M B ((names i).eval ρ) :=
    Fin.cases (check_name_l M (check_range_l M Z) hb cw)
      (Fin.cases (check_name_l M (check_range_l M Z) hb cr)
        (Fin.cases (check_name_l M (check_range_l M Z) hb cg) (fun k => k.elim0))) i
  have force := forces_of_countable_generics_l (Γ := ZFC)
    kept_m kept_m_freeClosed data_m data_m_freeClosed names
    (.bound 7) (.bound 8) (.bound 9) (.bound 3)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN ⟨enum,onto⟩ η ord _ _ _ input H h gh ξ values => by
      obtain ⟨real,ok,h₀,h₁,h₂⟩ := (data_sat_l ZN η).mp input
      obtain ⟨j,ck,jf,ji⟩ := check_map_l ord ZN h gh
      have gr x := (gval_check_map_l ord ZN h gh j ck x (j x)).mpr rfl
      have eq₀ : j (η.bound 0) = ξ.bound 0 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₀,values 0⟩
      have eq₁ : j (η.bound 1) = ξ.bound 1 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₁,values 1⟩
      have eq₂ : j (η.bound 2) = ξ.bound 2 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₂,values 2⟩
      apply (kept_sat_l (preserves_zf_l ord ZN h) ξ).mpr
      change Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l ord ZN h)))
        (ξ.bound 0) (ξ.bound 1) →
        Phi (preserves_zf_l ord ZN h) (ξ.bound 0) (ξ.bound 1) (ξ.bound 2)
      rw [← eq₀,← eq₁,← eq₂]
      exact countable_preservation CN ord h enum onto gh j ck ji jf real ok)
    Z CM ρ O named hb ne data
  have same : (fun i => (names i).eval ρ) = (fun i : Fin 3 => [t₀,t₁,t₂].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
  exact (forces_env_l Z.1 _ kept_m_freeClosed _ _ (congrFun same) _).mp force

/-- Lemma 3.3, generic formulation for the tree criterion. The check map j
is arbitrary subject to the indicated ground-value equations. -/
theorem phi_no_new_reals {w R Γ} (reals : Baire_d I w R) (good : Phi Z w R Γ)
    (j : M.Domain → E.Domain) (ground : ∀ a, Gval_d M B U z G a (j a))
    (same : Baire_d J (j w) (j R)) :
    Phi ZE (j w) (j R) (j Γ) := by
  obtain ⟨b,gb⟩ := g.inhabited
  have hb := g.proper b gb
  obtain ⟨t₀,c₀,n₀,_⟩ := zf_check_l M Z hb.1 w
  obtain ⟨t₁,c₁,n₁,_⟩ := zf_check_l M Z hb.1 R
  obtain ⟨t₂,c₂,n₂,_⟩ := zf_check_l M Z hb.1 Γ
  have value {x t} (ct : Check_d M b x t) (nt : Name_d M B t) :
      Qval_d M B U z G t (j x) := by
    obtain ⟨v,hv⟩ := name_value_l (R := U) (z := z) (U := G) nt
    exact ((ground _).unique_l O Z g ⟨b,t,gb,ct,hv⟩).symm ▸ hv
  let ρ : Env M 3 := ⟨fun i => [t₀,t₁,t₂].get i, fun _ => b⟩
  let η : Env E 3 := ⟨fun i => [j w,j R,j Γ].get i, fun _ => j b⟩
  have val (i : Fin 3) : Qval_d M B U z G (ρ.bound i) (η.bound i) :=
    Fin.cases (value c₀ n₀) (Fin.cases (value c₁ n₁) (Fin.cases (value c₂ n₂)
      (fun k => k.elim0))) i
  have sat := (forcing_closed_truth_l Z O g kept_m kept_m_freeClosed ρ η val).mp
    ⟨b,gb,forces_kept CM O reals good hb.1 hb.2 c₀ c₁ c₂⟩
  exact (kept_sat_l ZE η).mp sat same

/-- In particular, the old collection Γ is included in the new collection.
Both are actual sets of the respective models, not types of Lean predicates. -/
theorem lemma33 {w R Γ} (reals : Baire_d I w R) (g₀ : Gamma Z w R Γ)
    (j : M.Domain → E.Domain) (ground : ∀ a, Gval_d M B U z G a (j a))
    (same : Baire_d J (j w) (j R))
    {Γ' : E.Domain} (g₁ : Gamma ZE (j w) (j R) Γ') :
    E.MemberSubset (j Γ) Γ' := by
  have ok : Phi Z w R Γ := fun A => (g₀ A).mp
  exact fun X hx => (g₁ X).mpr (phi_no_new_reals CM O g reals ok j ground same X hx)

/-- Internally countably closed posets add no Baire-space points. -/
theorem baire_closed {w R} (reals : Baire_d I w R)
    (hc : Closed_d I B U z w)
    {b} (gb : G b) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M b a t → Qval_d M B U z G t (j a))
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) :
    Baire_d J (j w) (j R) := by
  have dist := closed_distributive_l O Z (ZFC.dc_l I CM reals.1) reals.1 hc
  refine ⟨image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) reals.1,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (jf R y).mp hy
    exact image_function_l j ji jf ((reals.2 x).mp hx)
  · intro hy
    obtain ⟨x,hx,eq⟩ := no_new_functions_l O Z g dist gb j ck jf hy
    exact (jf R y).mpr ⟨x,(reals.2 x).mpr hx,eq⟩

end Preservation

end UltimateL.Sealing

