import UltimateL_WoodinGHBoundedLayerPair

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


section Gate
variable {N : Structure.{0}} {𝒞 : OrderedPairConvention} (I₁ : 𝒞.Interpretation N)
set_predicate GhLayerGate / ghLayerGate_m (w R q η c) in N using I₁ :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ (∀ r, r ∈ R ↔ Fn0_d(w,w,r)) ∧ oc_pair_sat_l(η,q,c)⟫
end Gate

variable {c : M.Domain} (real : Baire_d J w R) (tr : M.TransitiveSet T)
    (ne : Nonempty {u // M.mem u T}) (rd : Rd_closed_d T) (wt : M.mem w T) (rt : M.mem R T)

section Local
local_alias "N" => rt_model_l T ne
local_alias "I₀" => rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)

include Z real tr rd wt rt in
theorem gh_layer_gate_read (u V p a b : N.Domain) :
    GhLayerGate I₀ u V p a b ↔ u.val = w ∧ V.val = R ∧ GhPairCert J T a.val p.val b.val := by
  let m : N.Domain := ⟨w,wt⟩
  let r : N.Domain := ⟨R,rt⟩
  have ext := rt_model_ext_l Z.1 tr ne
  have space (y : N.Domain) : N.mem y r ↔ Fn0_d (M:=N) m m y :=
    (real.2 y.val).trans ((⟨fn0_of_function_l K,fn0_function_l K⟩ : _ ↔ Fn0_d w w y.val).trans
      (rt_fn_l tr ne Z.1 m m y).symm)
  constructor
  · rintro ⟨uw,read,pair⟩
    obtain rfl : u = m := uw.eq_l ext (rt_omega_l tr ne Z.1 m real.1)
    have vr : V = r := ext.eq_of_same_members _ _ (fun y => (read y).trans (space y).symm)
    exact ⟨rfl,congrArg Subtype.val vr,(gh_pair_cert_read Z tr ne rd a p b).mp pair⟩
  · rintro ⟨eu,ev,pair⟩
    have um : u = m := Subtype.ext eu
    have vr : V = r := Subtype.ext ev
    rw [um,vr]
    exact ⟨rt_omega_l tr ne Z.1 m real.1,space,(gh_pair_cert_read Z tr ne rd a p b).mpr pair⟩

end Local

#print axioms gh_layer_gate_read
end UltimateL.Intro.RankMarker
