import UltimateL_TreePreservation
import UltimateL_Maximality


/-!
# Poveda §3.4: forcing premise and the tower inclusion

We prove the countably closed forcing premise in every ZFC model.
The actual stationary tower and the application of Theorem 2.1 are not
constructed here. The converse inclusion is a separate input (Steel).
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

open UltimateL.Maximality
universe u v t
variable {M : Structure.{u}}

section BoxSyntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate ClosedInput / closedInput_m (a:10) bound in M using Z, Z.1, I
    satisfies closedInput_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) ∧ phi_sat_l(a[0] ,a[1] ,a[2]) ∧
    closed_sat_l(a[7] ,a[8] ,a[9] ,a[0]) ∧
    check_sat_l(a[3] ,a[0] ,a[4]) ∧ check_sat_l(a[3] ,a[1] ,a[5]) ∧
    check_sat_l(a[3] ,a[2] ,a[6])⟫

set_predicate Phi3 / phi3_m (a:3) bound in M using Z satisfies phi3_sat_l :=
  ⟪phi_sat_l(a[0] ,a[1] ,a[2])⟫

end BoxSyntax
section Box
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {B U z : M.Domain} (O : Cond_order_d M B U z)
include O in
/-- Every positive condition of every internally countably closed
forcing forces that each member of Γ is universally Baire. -/
theorem forces_closed {w R Γ} (reals : Baire_d I w R) (good : Phi Z w R Γ)
    (hc : Closed_d I B U z w)
    {b} (hb : M.mem b B) (ne : b ≠ z) {t₀ t₁ t₂}
    (cw : Check_d M b w t₀) (cr : Check_d M b R t₁) (cg : Check_d M b Γ t₂) :
    Forces_d M B U z phi3_m ⟨fun i => [t₀,t₁,t₂].get i, fun _ => b⟩ b := by
  let ρ : Env M 10 := ⟨fun i => [w,R,Γ,b,t₀,t₁,t₂,B,U,z].get i, fun _ => b⟩
  have data : Formula.satisfies ρ closedInput_m :=
    (closedInput_sat_l Z ρ).mpr ⟨reals,good,hc,cw,cr,cg⟩
  let names : Fin 3 → Term 10 := fun i => .bound ([4,5,6].get i)
  have named (i : Fin 3) : Name_d M B ((names i).eval ρ) :=
    Fin.cases (check_name_l M (check_range_l M Z) hb cw)
      (Fin.cases (check_name_l M (check_range_l M Z) hb cr)
        (Fin.cases (check_name_l M (check_range_l M Z) hb cg) (fun k => k.elim0))) i
  have force := forces_of_countable_generics_l (Γ := ZFC)
    phi3_m phi3_m_freeClosed closedInput_m closedInput_m_freeClosed names
    (.bound 7) (.bound 8) (.bound 9) (.bound 3)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN _ η ord _ _ _ input H h gh ξ values => by
      obtain ⟨real,ok,cl,h₀,h₁,h₂⟩ := (closedInput_sat_l ZN η).mp input
      obtain ⟨j,ck,jf,ji⟩ := check_map_l ord ZN h gh
      have gr x := (gval_check_map_l ord ZN h gh j ck x (j x)).mpr rfl
      have eq₀ : j (η.bound 0) = ξ.bound 0 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₀,values 0⟩
      have eq₁ : j (η.bound 1) = ξ.bound 1 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₁,values 1⟩
      have eq₂ : j (η.bound 2) = ξ.bound 2 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,h₂,values 2⟩
      apply (phi3_sat_l (preserves_zf_l ord ZN h) ξ).mpr
      change Phi (preserves_zf_l ord ZN h) (ξ.bound 0) (ξ.bound 1) (ξ.bound 2)
      rw [← eq₀,← eq₁,← eq₂]
      exact phi_no_new_reals CN ord h real ok j gr
        (baire_closed CN ord h real cl gh j ck ji jf))
    Z CM ρ O named hb ne data
  have same : (fun i => (names i).eval ρ) = (fun i : Fin 3 => [t₀,t₁,t₂].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
  exact (forces_env_l Z.1 _ phi3_m_freeClosed _ _ (congrFun same) _).mp force

attribute [local simp] phi3_m_freeClosed in
set_predicate BoxPhi / boxPhi_m (w R Γ) in M using
    phi3_m, phi3_m_freeClosed, I, Z.1 satisfies boxPhi_sat_l :=
  ⟪∀ P Q z, cond_order_sat_l(P,Q,z) → closed_sat_l(P,Q,z,w) →
    ∀ b ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(b,z) → (∃ τ:3,
      check_sat_l(b,w,τ[0]) ∧ check_sat_l(b,R,τ[1]) ∧ check_sat_l(b,Γ,τ[2]) ∧
      force_at_anchor_sat_l(τ,P,Q,z,b,b))⟫

/-- Definable, internal necessity with the given three check parameters. -/
theorem box_of_phi {w R Γ} (reals : Baire_d I w R) (good : Phi Z w R Γ) :
    BoxPhi CM w R Γ := by
  intro P Q r ord cl b hb ne
  obtain ⟨tw,cw,_,_⟩ := zf_check_l M Z hb w
  obtain ⟨tr,cr,_,_⟩ := zf_check_l M Z hb R
  obtain ⟨tg,cg,_,_⟩ := zf_check_l M Z hb Γ
  exact_pack ⟨fun i => [tw,tr,tg].get i,cw,cr,cg,forces_closed CM ord reals good cl hb ne cw cr cg⟩

end Box

/-- Truth-preserving for all formulas with a finite row of formal parameters
and no leftover unassigned free variables, as in `ft_project_elementary_l`. This
hypothesis does not say that j enumerates all members of its values. -/
def Elementary {V : Structure.{u}} {N : Structure.{v}} (j : V.Domain → N.Domain) : Prop :=
  ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env V n,
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ

/-- Transfer the two indicated first-order facts to the inner target.
In particular this step gives no claim that j(Γ) is j''Γ. -/
theorem gamma_elementary {N : Structure.{v}}
    (Z : M.Models ZF) (ZN : N.Models ZF) (j : M.Domain → N.Domain) (el : Elementary j)
    {w R Γ : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : Gamma Z w R Γ) :
    Baire_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j R) ∧ Gamma ZN (j w) (j R) (j Γ) := by
  let ρ : Env M 3 := ⟨fun i => [w,R,Γ].get i,fun _ => w⟩
  let η := image_env_l j ρ
  have rb := (baire_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ρ (.bound 0) (.bound 1)).mpr real
  have gc := (gamma_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2)).mpr good
  exact ⟨(baire_sat_l (kp_pair_l (ZF.modelsKP ZN)) ZN.1 η (.bound 0) (.bound 1)).mp
    ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp rb), (gamma_sat_l ZN η (.bound 0) (.bound 1) (.bound 2)).mp ((el _ (gamma_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp gc)⟩

/-- Package the ω, reals and collection parameters as (ω,(R,Γ)). -/
def Args (b w R Γ : M.Domain) : Prop :=
  ∃ p, KPair_d M p R Γ ∧ KPair_d M b w p

theorem args_exists (Z : M.Models ZF) (w R Γ : M.Domain) : ∃ b, Args b w R Γ := by
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total R Γ
  obtain ⟨b,hb⟩ := (kp_pair_l (ZF.modelsKP Z)).total w p
  exact ⟨b,p,hp,hb⟩

theorem args_unique {b w R Γ w' R' Γ' : M.Domain}
    (h : Args b w R Γ) (k : Args b w' R' Γ') :
    w = w' ∧ R = R' ∧ Γ = Γ' := by
  obtain ⟨p,hp,hb⟩ := h
  obtain ⟨q,hq,kb⟩ := k
  obtain ⟨eq,rfl⟩ := kpair_injective_l M hb kb
  exact ⟨eq,kpair_injective_l M hp hq⟩

section Max
variable {D : Structure.{v}} (CM : M.Models ZFC) (ZD : D.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
variable (i : M.Domain → D.Domain)

/-- The box is evaluated in M. Only triples that encode the real space correctly
both there and in D = V[J] are needed for this instance. -/
def BoxAt (a : D.Domain) : Prop :=
  ∃ b w R Γ, i b = a ∧ Args b w R Γ ∧
    Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧
    Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i w) (i R) ∧ BoxPhi CM w R Γ

/-- Unpack the parameters and evaluate the tree criterion in D = V[J]. -/
def TrueAt (a : D.Domain) : Prop :=
  ∃ w R Γ, Args a w R Γ ∧ Phi ZD w R Γ

/-- Exactly the maximality instance needed, as an explicit hypothesis.
The reduction of the tree formula to a Π₂ code is not implicit in this definition. -/
def PhiMaximality : Prop :=
  TowerMaximality D (fun a => ∃ b, i b = a) (BoxAt CM ZD i) (TrueAt ZD)

/-- Remark 3.5: in the forward direction no Steel inclusion is used. -/
theorem tower_forward
    (full : ∀ a y, D.mem y (i a) ↔ ∃ b, M.mem b a ∧ i b = y)
    (max : PhiMaximality CM ZD i)
    {w R Γ : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : Gamma Z w R Γ)
    (realD : Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i w) (i R))
    {Γ' : D.Domain} (allD : Gamma ZD (i w) (i R) Γ') :
    D.MemberSubset (i Γ) Γ' := by
  obtain ⟨b,hb⟩ := args_exists Z w R Γ
  have bx := box_of_phi CM real (Γ := Γ) (fun A => (good A).mp)
  obtain ⟨w',R',G',ha,hφ⟩ := max (i b) ⟨b,rfl⟩ ⟨b,w,R,Γ,rfl,hb,real,realD,bx⟩
  obtain ⟨p,hp,hc⟩ := hb
  have old : Args (i b) (i w) (i R) (i Γ) :=
    ⟨i p,image_kpair_l i full hp,image_kpair_l i full hc⟩
  obtain ⟨rfl,rfl,rfl⟩ := args_unique ha old
  exact fun A hA => (allD A).mpr (hφ A hA)

end Max

/-- The generic-instance conclusion of Theorem 3.4, conditional on the
corresponding tower's maximality and Steel's converse. Here M is the
ground, N the inner target, and D the ambient generic extension. The
hypothesis `allD` uses the same real parameter; the agreement of reals
is supplied by the caller, not inferred from transitivity. -/
theorem theorem34 {N : Structure.{v}} {D : Structure.{t}}
    (Z : M.Models ZF) (CN : N.Models ZFC) (ZD : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Elementary j)
    (i : N.Domain → D.Domain) (full : ∀ a y, D.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (max : PhiMaximality CN ZD i)
    {w R Γ : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : Gamma Z w R Γ) {Γ' : D.Domain}
    (realD : Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i (j w)) (i (j R)))
    (allD : Gamma ZD (i (j w)) (i (j R)) Γ')
    (steel : D.MemberSubset Γ' (i (j Γ))) : i (j Γ) = Γ' := by
  obtain ⟨rn,gn⟩ := gamma_elementary Z (ZFC.models_zf_l CN) j el real good
  have forward := tower_forward CN ZD i full max rn gn realD allD
  exact ZD.1.eq_of_same_members _ _ fun A => ⟨forward A,steel A⟩

end UltimateL.Sealing

