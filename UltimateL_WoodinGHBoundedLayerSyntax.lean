import UltimateL_WoodinGHBoundedLayerGate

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


noncomputable def ghLayerExists (φ : Formula 1 14) : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (φ))))))))))))

theorem gh_layer_exists_closed (φ : Formula 1 14) (cl : φ.FreeClosed) :
    (ghLayerExists φ).FreeClosed := cl

theorem gh_layer_exists_read (φ : Formula 1 14) (y b : M.Domain) :
    Formula.satisfies (⟨Fin.cases y (fun _ => b),fun _ => b⟩ : Env M 2) (ghLayerExists φ) ↔
    ∃ u V p a j L P H S A F W : M.Domain, Formula.satisfies (((((((((((((⟨Fin.cases y (fun _ => b),fun _ => b⟩ : Env M 2).push u).push V).push p).push a).push j).push L).push P).push H).push S).push A).push F).push W) φ := by
  simp only [ghLayerExists, Formula.satisfies_exists_iff]

noncomputable def ghLayerGate14 : Formula 1 14 :=
  ghLayerGate_m (𝒞:=kpair_convention_l) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 13)

theorem gh_layer_gate14_closed : ghLayerGate14.FreeClosed :=
  ghLayerGate_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

noncomputable def ghLayerBody14 : Formula 1 14 :=
  ghLayerBody_m (.bound 11) (.bound 10) (.bound 12) (.bound 9) (.bound 7) (.bound 6) (.bound 5)
    (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)

theorem gh_layer_body14_closed : ghLayerBody14.FreeClosed :=
  gh_layer_body_closed _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem gh_layer_body14_delta : ghLayerBody14.IsDelta0 := gh_layer_body_delta ..

/-- Argument 0 is the real being tested, argument 1 is one ordinal,
unpacked in the carrier itself. Neither the seed nor any outside
constant is a free parameter. -/
noncomputable def ghLayerDecoder : Formula 1 2 :=
  ghLayerExists (.conj ghLayerGate14 ghLayerBody14)

theorem gh_layer_decoder_closed : ghLayerDecoder.FreeClosed :=
  gh_layer_exists_closed _ ⟨gh_layer_gate14_closed,gh_layer_body14_closed⟩

#print axioms gh_layer_exists_read
#print axioms gh_layer_decoder_closed
end UltimateL.Intro.RankMarker
