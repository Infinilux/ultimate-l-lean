import UltimateL_WoodinIssue30FactorBranch
/-!
# A signed branch in the common model determines the factor's true bit

Only the chosen side is used. Ranks reflect this particular branch
from the common model after the point has been identified in K.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

def side {α : Type} (b : Bool) (p q : α) := if b then p else q

theorem map_side {α β : Type} (f : α → β) (b : Bool) (p q : α) :
    f (side b p q) = side b (f p) (f q) := by cases b <;> rfl

theorem image_ground_pair (C : M.Models ZFC) (c : K.Models ZFC) (el : Elementary j)
    {D S : M.Domain} :
    GroundPair Z w R A b Y D T S ↔
      GroundPair (ZFC.models_zf_l c) (j w) (j R) (j A) (j b) (j Y) (j D) (j T) (j S) := by
  let ρ : Env M 8 := ⟨fun i => [w,R,A,b,Y,D,T,S].get i,fun _ => w⟩
  apply (groundPair_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
  apply (el _ (groundPair_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
  exact groundPair_sat_l (ZFC.models_zf_l c) (image_env_l j ρ) _ _ _ _ _ _ _ _

theorem side_tree {D T₀ T₁ : M.Domain} (p : Tree_d (M:=M) D T₀)
    (q : Tree_d (M:=M) D T₁) (b : Bool) : Tree_d (M:=M) D (side b T₀ T₁) := by
  cases b
  · exact q
  · exact p

theorem side_bit (C : M.Models ZFC) {D S x : M.Domain}
    (P : GroundPair Z w R A b Y D T S)
    (rx : Fn0_d (M:=M) w w x) (bit : Bool)
    (branch : Tp_projection_d I w w Y D (side bit T S) x) :
    M.mem x A ↔ bit = true := by
  have signs := P.2.2.2.2.2 x rx
  cases bit
  · exact ⟨fun h => ((signs.2.mp branch) h).elim,fun h => (Bool.false_ne_true h).elim⟩
  · exact ⟨fun _ => rfl,fun _ => signs.1.mp branch⟩

namespace TwinGround
variable (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK

open Measure
local_alias "Iw" => kp_pair_l kW
local_alias "In" => kp_pair_l kN
local_alias "Ik" => kp_pair_l kK
local_alias "lo" => F.u.map
local_alias "hi" => (F.v.map ∘ F.j)
variable {A R B Y D T S : F.W.Domain}


set_option maxHeartbeats 1800000 in
theorem factor_bit {n : Nat} {φ : UnarySchema n} {a : Env F.W n}
    (P : GroundPair zW F.n R A B Y D T S)
    (ex : Issue30Exact φ a F.n A) (bit : Bool)
    {z : F.K.Domain} (real : F.K.mem z F.Q)
    (branch : Tp_projection_d In (lo F.n) (lo F.n) (lo Y) (lo D)
      (lo (side bit T S)) (F.v.map z)) :
    φ.denote (image_env_l F.j a) z ↔ bit = true := by
  have E := (image_ground_pair F.cw F.ck F.elem).mp P
  have fx := (F.actual.2 z).mp real
  have rx := fn0_of_function_l kK fx
  have yn := P.1.1
  have copy := F.branch_to_factor yn P.2.1 E.2.1 P.2.2.1 E.2.2.1
    (side_tree P.2.2.2.1 P.2.2.2.2.1 bit) branch
  simp only [Function.comp_apply,map_side F.j] at copy
  have branch' := tp_projection_reflect_l zK zN F.v.map F.v.inj F.v.full E.1.1
    (image_omega_kp_l F.v.map F.v.inj F.v.full zK kN E.1.1) (ZFC.dc_l Ik F.ck E.1.1)
    E.2.1 E.2.2.1 (side_tree E.2.2.2.1 E.2.2.2.2.1 bit) fx copy
  have read := (image_exact F.cw F.ck F.elem).mp ex z
  exact ((read.trans (and_iff_right rx)).symm).trans (side_bit F.ck E rx bit branch')

end TwinGround
#print axioms image_ground_pair
#print axioms side_bit
#print axioms TwinGround.factor_bit
end UltimateL.Intro.WeakCollapse.Steel66
