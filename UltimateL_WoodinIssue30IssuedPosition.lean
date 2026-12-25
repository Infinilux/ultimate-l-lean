import UltimateL_WoodinIssue30PointPacket
/-!
# A successful positional reading need not have a positive real

Transfer the existence of a successful position independently of any
query bit; the empty success set is allowed. The same formula remembers
the supplied upper bound, not a promise of equality of the positions.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
namespace Packet
variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema (issue30AddressSchema τ)
variable (zz : M.Models ZF)

set_predicate Issued / issued_m (p S x f g β) in M using zz, zz.1, (ZF.modelsKP zz) :=
  ⟪∃ δ B, KP.ord0_sat_l(δ) ∧ (Formula.satisfies_extensionalEq_iff_eq(δ,β) ∨ δ ∈ β) ∧
    Issue30Psi[σ,target] (p,S,x,f,g,δ,B)⟫

variable (a : Packet M) {N : Structure.{0}}

def issued (z : M.Models ZF) (ψ : Rt_form_m 4) : Prop :=
  Issued ψ z a.p a.tree a.x a.f a.g a.β

theorem issued_elem (z : M.Models ZF) (u : N.Models ZF)
    {e : M.Domain → N.Domain} (el : Elementary e) :
    a.issued z ψ ↔ (a.map e).issued u ψ := by
  let ρ := a.row a.y a.y
  refine Iff.trans (issued_sat_l ψ z ρ
    (.bound 3) (.bound 1) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm ?_
  exact (el _ (issued_m_freeClosed ψ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl) ρ).trans
      (issued_sat_l ψ u (image_env_l e ρ) _ _ _ _ _ _)

end Packet
#print axioms Packet.issued_elem
end UltimateL.Intro.WeakCollapse.Steel66
