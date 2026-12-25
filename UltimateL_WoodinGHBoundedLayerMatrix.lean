import UltimateL_WoodinGHBoundedLayerSyntax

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


variable {c : M.Domain} (real : Baire_d J w R) (tr : M.TransitiveSet T)
    (ne : Nonempty {u // M.mem u T}) (rd : Rd_closed_d T) (wt : M.mem w T) (rt : M.mem R T)

section Local
local_alias "N" => rt_model_l T ne
local_alias "I₀" => rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)

include Z tr in
theorem gh_layer_body14_read (ρ : Env N 14)
    (hw : M.IsOmega (ρ.bound 11).val) :
    Formula.satisfies ρ ghLayerBody14 ↔
      GhLayerCore (M:=M) (ρ.bound 11).val (ρ.bound 10).val (ρ.bound 12).val (ρ.bound 9).val (ρ.bound 7).val (ρ.bound 6).val (ρ.bound 5).val (ρ.bound 8).val (ρ.bound 4).val (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val (ρ.bound 0).val ∧
        GhLayerLowDecode Z (ρ.bound 6).val (ρ.bound 11).val (ρ.bound 9).val (ρ.bound 12).val :=
  (rt_model_delta_l tr ne gh_layer_body14_delta ρ).trans
    (gh_layer_body_read Z (image_env_l (fun v : N.Domain => v.val) ρ)
      (.bound 11) (.bound 10) (.bound 12) (.bound 9) (.bound 7)
      (.bound 6) (.bound 5) (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0) hw)

include Z real tr rd wt rt in
theorem gh_layer_gate14_read (ρ : Env N 14) :
    Formula.satisfies ρ ghLayerGate14 ↔
      (ρ.bound 11).val = w ∧ (ρ.bound 10).val = R ∧
      GhPairCert J T (ρ.bound 8).val (ρ.bound 9).val (ρ.bound 13).val :=
  (ghLayerGate_sat_l I₀ (rt_model_ext_l Z.1 tr ne) ρ (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 13)).trans
    (gh_layer_gate_read Z real tr ne rd wt rt _ _ _ _ _)

include Z real tr rd wt rt in
set_option maxHeartbeats 1000000 in
theorem gh_layer_matrix_read (u V p a j L P H S A F W y b : N.Domain) :
    Formula.satisfies (((((((((((((⟨Fin.cases y (fun _ => b),fun _ => b⟩ : Env N 2).push u).push V).push p).push a).push j).push L).push P).push H).push S).push A).push F).push W) (.conj ghLayerGate14 ghLayerBody14) ↔
      u.val = w ∧ V.val = R ∧ GhPairCert J T a.val p.val b.val ∧
      GhLayerCore (M:=M) u.val V.val y.val p.val j.val L.val P.val a.val H.val S.val A.val F.val W.val ∧
        GhLayerLowDecode Z L.val u.val p.val y.val := by
  let ρ : Env N 14 := (((((((((((((⟨Fin.cases y (fun _ => b),fun _ => b⟩ : Env N 2).push u).push V).push p).push a).push j).push L).push P).push H).push S).push A).push F).push W)
  have gate : Formula.satisfies ρ ghLayerGate14 ↔
      u.val = w ∧ V.val = R ∧ GhPairCert J T a.val p.val b.val :=
    gh_layer_gate14_read Z real tr ne rd wt rt ρ
  have body (uw : u.val = w) : Formula.satisfies ρ ghLayerBody14 ↔
      GhLayerCore (M:=M) u.val V.val y.val p.val j.val L.val P.val a.val H.val S.val A.val F.val W.val ∧
        GhLayerLowDecode Z L.val u.val p.val y.val :=
    gh_layer_body14_read Z tr ne ρ (show M.IsOmega u.val from uw.symm ▸ real.1)
  rw [Formula.satisfies_conj_iff]
  exact ⟨fun ⟨g,h⟩ => let v := gate.mp g; ⟨v.1,v.2.1,v.2.2,(body v.1).mp h⟩,
    fun ⟨u',v',pair,yes⟩ => ⟨gate.mpr ⟨u',v',pair⟩,(body u').mpr yes⟩⟩

end Local

#print axioms gh_layer_body14_read
#print axioms gh_layer_gate14_read
#print axioms gh_layer_matrix_read
end UltimateL.Intro.RankMarker
