import UltimateL_WoodinIssue30LowTable
/-!
# A single ambient formula for genuine bounded fronts

Only the carrier of the ordinary collapse needs an additional finite
reflection test. Genericity and the table are verified directly in M.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


section
variable (J : M.Models KP)
set_predicate HasOrdinary / hasOrdinary_m (a:3) bound in M using J :=
  ⟪∃ A S, Standard(a[0] ,a[1] ,A,a[2] ,S)⟫
end

noncomputable def ordinaryQ : Lr_formula := ⟨3,hasOrdinary_m,hasOrdinary_m_freeClosed⟩

set_predicate InFront / inFront_m (W π L G w α P H) in M using I,Z.1,k,C :=
  ⟪α ∈ L ∧ (∃ a p, rd_entry0_sat_l(α,a,π) ∧ rd_entry0_sat_l(P,p,π) ∧
      ∃ A S, Standard(w,a,A,p,S)) ∧ OldGeneric(W,P,H) ∧ LowTable(W,π,L,G,P,H)⟫

namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

theorem ordinary_iff (hw : M.IsOmega w) (test : ordinaryQ ∈ Φ) (α P : D.left.Domain) :
    (∃ A S, Standard s.native D.wLeft α A P S) ↔
      ∃ A S, Standard k w (s.π α) A (s.π P) S := by
  let ρ : Env D.left 3 := ⟨fun i => [D.wLeft,α,P].get i,fun _ => α⟩
  have e := s.ground.sat ordinaryQ test ρ
  change Formula.satisfies ρ hasOrdinary_m ↔ Formula.satisfies (image_env_l s.π ρ) hasOrdinary_m at e
  rw [hasOrdinary_sat_l s.native,hasOrdinary_sat_l k] at e
  change (∃ A S, Standard s.native D.wLeft α A P S) ↔
    ∃ A S, Standard k (s.π D.wLeft) (s.π α) A (s.π P) S at e
  rwa [D.ground.unique_l (s.gp D.wLeft) (D.ground.omega_l Z hw)] at e

theorem front_iff (hw : M.IsOmega w) (q : OnStages Φ) (test : ordinaryQ ∈ Φ)
    (α P : D.left.Domain) (H : M.Domain) :
    InFront (C:=C) D.W D.P s.stages.l.val s.G w α.val P.val H ↔ s.Front α P H := by
  constructor
  · rintro ⟨al,⟨a,p,ea,ep,A,S,h⟩,gen,tab⟩
    obtain rfl := D.ground.unique_l (s.gp α) ea
    obtain rfl := D.ground.unique_l (s.gp P) ep
    obtain ⟨X,R,std⟩ := (s.ordinary_iff hw test α P).mpr ⟨A,S,h⟩
    obtain ⟨sub,g⟩ := (Collapses.native_generic D std).mp gen
    exact ⟨⟨al,sub,X,R,std,g⟩,(s.low_iff q P H).mp tab⟩
  · rintro ⟨⟨al,sub,A,S,std,gen⟩,tab⟩
    exact ⟨al,⟨_,_,s.gp α,s.gp P,(s.ordinary_iff hw test α P).mp ⟨A,S,std⟩⟩,
      (Collapses.native_generic D std).mpr ⟨sub,gen⟩,(s.low_iff q P H).mpr tab⟩

theorem read_iff {A P : D.left.Domain} {H x : M.Domain}
    (sq : D.left.IsCartesianProduct (kp_pair_l s.native) A D.wLeft D.wLeft)
    (sub : M.MemberSubset H P.val) :
    GivenTable (M:=M) D.W A.val P.val H x ↔ ReadsReal D s.native H x := by
  rw [s.given_iff]
  constructor
  · rintro ⟨F,read⟩
    refine ⟨A,sq,F,fun d hd => (read d hd).trans ?_⟩
    exact ⟨fun ⟨c,h,dc⟩ => ⟨c,h.1,dc⟩,fun ⟨c,h,dc⟩ => ⟨c,⟨h,sub _ h⟩,dc⟩⟩
  · rintro ⟨B,sq',F,read⟩
    obtain rfl := product_unique s.native sq sq'
    refine ⟨F,fun d hd => (read d hd).trans ?_⟩
    exact ⟨fun ⟨c,h,dc⟩ => ⟨c,⟨h,sub _ h⟩,dc⟩,fun ⟨c,h,dc⟩ => ⟨c,h.1,dc⟩⟩

end SmallFactor
#print axioms SmallFactor.front_iff
#print axioms SmallFactor.read_iff
end UltimateL.Intro.WeakCollapse.Steel66
