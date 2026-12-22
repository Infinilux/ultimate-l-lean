import UltimateL_ResidualBranch
import UltimateL_Sealing

/-!
# Poveda §3.4: applying maximality to the topological Π₂ code

Convert the tree-criterion forcing theorem to one for the literal Π₂ formula.
The tree-to-topological direction in each generic extension is proved, not
postulated. Only the converse in the initial model is needed in the
applications to actual stationary towers.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem pi_closed (φ : Matrix) : (piCode φ).FreeClosed := φ.code.closed

set_predicate TransferInput / transferInput_m (a:9) bound in M using CM, Z, Z.1, I
    satisfies transferInput_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) ∧ boxPhi_sat_l(a[0] ,a[1] ,a[2]) ∧
    (∃ t, kpair_sat_l(t,a[1] ,a[2]) ∧ kpair_sat_l(a[3] ,a[0] ,t)) ∧
    check_sat_l(a[5] ,a[3] ,a[4]) ∧ closed_sat_l(a[6] ,a[7] ,a[8] ,a[0])⟫

variable {B U z : M.Domain} (O : Cond_order_d M B U z)
variable {G} (g : Generic_d M B U z G)
local_alias "E" => extension_l M Z B U z G
local_alias "ZE" => preserves_zf_l O Z g

/-- Direct specialization of the forcing theorem to the internal box. -/
theorem phi_of_box {w R Γ} (bx : BoxPhi CM w R Γ)
    (hc : Closed_d I B U z w)
    {b} (gb : G b) (j : M.Domain → E.Domain)
    (ck : ∀ a t, Check_d M b a t → Qval_d M B U z G t (j a)) :
    Phi ZE (j w) (j R) (j Γ) := by
  obtain_dep ⟨τ,c₀,c₁,c₂,force⟩ := bx B U z O hc b (g.proper b gb).1 (g.proper b gb).2
  let ρ : Env M 3 := ⟨τ,fun _ => b⟩
  let η : Env E 3 := ⟨fun i => [j w,j R,j Γ].get i,fun _ => j b⟩
  have values : ∀ i, Qval_d M B U z G (ρ.bound i) (η.bound i) :=
    Fin.cases (ck _ _ c₀) (Fin.cases (ck _ _ c₁) (Fin.cases (ck _ _ c₂) (fun k => k.elim0)))
  exact (phi3_sat_l ZE η).mp ((forcing_closed_truth_l Z O g phi3_m phi3_m_freeClosed ρ η values).mp
    ⟨b,gb,force⟩)

/-- The direction still needed in the original ground model. -/
def TopTree (Z₀ : M.Models ZF) : Prop :=
  ∀ {w R A}, Baire_d (kp_pair_l (ZF.modelsKP Z₀)) w R → M.MemberSubset A R →
    UniversalBaire (M := M) w R A → TreeUB Z₀ w A

theorem fmw_of_topTree (ground : TopTree Z) : FMW Z :=
  fun {_ _ _} real sub => ⟨ground real sub,tree_top Z CM real⟩

/-- The tree criterion implies the literal topological condition
for every member of an internal collection. -/
theorem top_of_phi {w R Γ} (real : Baire_d I w R) (h : Phi Z w R Γ) :
    TopPhi (M := M) w R Γ :=
  fun A ha => ⟨(h A ha).1,tree_top Z CM real (h A ha).2⟩

include O in
/-- Convert the tree box, not merely the ground assertion, into the
forcing premise for the Π₂ topological formula with parameter b. -/
theorem force_ub {w R Γ b : M.Domain}
    (args : Args b w R Γ) (real : Baire_d I w R) (bx : BoxPhi CM w R Γ)
    (hc : Closed_d I B U z w)
    {p t : M.Domain} (hp : M.mem p B) (ne : p ≠ z) (check : Check_d M p b t) :
    Forces_d M B U z (piCode ubMatrix) ⟨fun _ => t, fun _ => p⟩ p := by
  let ρ : Env M 9 := ⟨fun i => [w,R,Γ,b,t,p,B,U,z].get i,fun _ => p⟩
  have raw := (transferInput_sat_l CM ρ).mpr ⟨real,bx,args,check,hc⟩
  let names : Fin 1 → Term 9 := fun _ => .bound 4
  have named (i : Fin 1) : Name_d M B ((names i).eval ρ) :=
    check_name_l M (check_range_l M Z) hp check
  exact forces_of_countable_generics_l (Γ := ZFC)
    (piCode ubMatrix) (pi_closed _) transferInput_m transferInput_m_freeClosed names
    (.bound 6) (.bound 7) (.bound 8) (.bound 5)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN _ η ord _ _ _ input H h gh ξ values => by
      obtain ⟨reals,box,⟨q,hq,hb⟩,ch,cl⟩ := (transferInput_sat_l CN η).mp input
      obtain ⟨j,ck,jf,ji⟩ := check_map_l ord ZN h gh
      have gr x := (gval_check_map_l ord ZN h gh j ck x (j x)).mpr rfl
      have eq : j (η.bound 3) = ξ.bound 0 :=
        (gr _).unique_l ord ZN h ⟨_,_,gh,ch,values 0⟩
      have arg : Args (j (η.bound 3)) (j (η.bound 0)) (j (η.bound 1)) (j (η.bound 2)) :=
        ⟨j q,image_kpair_l j jf hq,image_kpair_l j jf hb⟩
      have newReal := baire_closed CN ord h reals cl gh j ck ji jf
      have newTree := phi_of_box CN ord h box cl gh j ck
      have sat := (sat_ubMatrix (preserves_zf_l ord ZN h) _).mpr
        ⟨_,_,_,arg,top_of_phi (preserves_zfc_l ord CN h) newReal newTree⟩
      apply (Formula.closed_env_l _ (pi_closed ubMatrix)
        (ρ := env _ (j (η.bound 3))) (η := ξ) ?_).mp sat
      exact funext (Fin.cases eq (fun i => i.elim0)))
    Z CM ρ O named hp ne raw

/-- A fixed matrix with a single checked parameter. We require every
positive condition of a countably closed poset to force the formula. -/
def MatrixBox (φ : Matrix) (w b : M.Domain) : Prop :=
  ∀ B U z, Cond_order_d M B U z → Closed_d I B U z w →
    ∀ p, M.mem p B → p ≠ z →
      ∃ t, Check_d M p b t ∧ Forces_d M B U z (piCode φ) ⟨fun _ => t,fun _ => p⟩ p

/-- Forcing of the tree criterion suffices for forcing the Π₂ sentence. -/
theorem matrix_box {w R Γ b : M.Domain}
    (args : Args b w R Γ) (real : Baire_d I w R) (bx : BoxPhi CM w R Γ) :
    MatrixBox CM ubMatrix w b := by
  intro B U z ord cl p hp ne
  obtain ⟨t,check,_,_⟩ := zf_check_l M Z hp b
  exact ⟨t,check,force_ub CM ord args real bx cl hp ne check⟩

variable {D : Structure.{v}} (ZD : D.Models ZF) (i : M.Domain → D.Domain)

/-- The instance is restricted to a formula of syntax ∀x∃y Δ₀, applied
to all b of the inner model. Here the box is the stronger countably
closed premise, usable with either tower under the appropriate closure
restriction. -/
def MatrixMaximality (φ : Matrix) : Prop :=
  TowerMaximality D (fun a => ∃ b, i b = a)
    (fun a => ∃ b w, i b = a ∧ M.IsOmega w ∧ MatrixBox CM φ w b)
    (Sat D φ)

/-- An application of maximality for one specific certified Π₂ formula
supplies the only maximality assumption of `theorem34`. -/
theorem phi_maximality_of_matrix
    (full : ∀ a y, D.mem y (i a) ↔ ∃ b, M.mem b a ∧ i b = y)
    (target : FMW ZD) (max : MatrixMaximality CM i ubMatrix) :
    PhiMaximality CM ZD i := by
  rintro a inside ⟨b,w,R,Γ,rfl,hb,real,realD,box⟩
  have bx := matrix_box CM hb real box
  have sat := max (i b) inside ⟨b,w,rfl,real.1,bx⟩
  obtain ⟨p,hp,hb'⟩ := hb
  have args : Args (i b) (i w) (i R) (i Γ) :=
    ⟨i p,image_kpair_l i full hp,image_kpair_l i full hb'⟩
  exact (sat_ubMatrix_iff_trueAt ZD args realD target).mp sat

/-- Tower sealing stated for the topological collection and the literal
matrix. As throughout, only a given generic diagram is considered. -/
theorem theorem34_matrix {V : Structure.{u}}
    (ZV : V.Models ZF) (j : V.Domain → M.Domain) (el : Elementary j)
    (full : ∀ a y, D.mem y (i a) ↔ ∃ b, M.mem b a ∧ i b = y)
    (ground : FMW ZV) (target : FMW ZD)
    (max : MatrixMaximality CM i ubMatrix)
    {w R Γ : V.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZV)) w R)
    (good : TopGamma (M := V) w R Γ)
    {Γ' : D.Domain} (realD : Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i (j w)) (i (j R)))
    (allD : TopGamma (M := D) (i (j w)) (i (j R)) Γ')
    (steel : D.MemberSubset Γ' (i (j Γ))) : i (j Γ) = Γ' :=
  theorem34 ZV CM ZD j el i full (phi_maximality_of_matrix CM ZD i full target max)
    real ((topGamma_iff_gamma ZV real ground).mp good) realD
    ((topGamma_iff_gamma ZD realD target).mp allD) steel

end UltimateL.Sealing
