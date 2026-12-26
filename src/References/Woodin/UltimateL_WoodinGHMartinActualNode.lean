import UltimateL_WoodinGHMartinWeaveGood
import UltimateL_WoodinGHMartinWeaveBad
import UltimateL_WoodinGHMartinBallotMeasure

/-! Combine the actual routing and the two actual outcome conclusions
in the positive-stage ballot node.  No route, weave-score comparison
or bad-witness comparison is a hypothesis of the result. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2600000 in
theorem gh_ms_node_from_actual_charts
    {w R I e E C η W Y N X FR P Q T δ Q' H T' J₀ digit G n σ : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (nw : M.mem n w) (positive : ∃ k, M.mem k n)
    (sf : Fn0_d w w σ)
    (live : ∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x C ∧ GhMSPaste Z w n σ u x)
    (good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c)
    (ord : M.IsOrdinal η) (fr : M.IsSetFunctionFromTo J FR X η)
    (norms : ∀ d W, Rd_entry_d d W N → M.IsSetFunction J W)
    (unique : ∀ d W W', Rd_entry_d d W N → Rd_entry_d d W' N → W = W')
    (scores : ∀ c h i a, Rd_entry_d c h Y →
      (Rd_entry_d i a h ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X FR c i a))
    (rank : ∀ P Q a b, Rd_entry_d P a FR → Rd_entry_d Q b FR →
      (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b))
    (space : M.IsFunctionSpace J W w η) (yf : Fn0_d C W Y)
    (od : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w P)
    (pair' : M.IsCartesianProduct J Q' w δ) (space' : Fseq_space_d J w Q' H)
    (chart : GhMSLexChart Z w P Q δ J₀)
    (branch : ∀ σ x y f h r, Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
      Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J J₀ h r →
      GhMSEval (M:=M) w e σ x y → (GhPlayBranch (M:=M) w δ Q' T' σ r ↔ GhPlayBranch (M:=M) w P Q T y f))
    (unpack : ∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
      Td_zip_d x f h ∧ Fseq_recode_d J J₀ h r)
    (dual : ∀ c, Fn0_d w w c → (Tp_projection_d J w w Q' H T' c ↔ ¬ GhMSGood (M:=M) w R e E c))
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀) :
    GhMSNode Z w R C δ Q' H T' G η Y n σ := by
  obtain ⟨D,U,V,F,o,o',z,g,h,L,A,M₀,M₁,data⟩ := gh_ms_actual_routing Z real idx enum mono nw positive
  refine ⟨⟨real.1,nw,od,pair',⟨W,yf⟩,?_⟩,sf,live,M₀,M₁,data.lanes,?_⟩
  · intro c r cr
    exact fn0_of_function_l K ((space r).mp (yf.bound_l cr).2)
  · intro u v t x a y _ _ _ weave px pa py
    exact ⟨gh_ms_actual_weave_good Z real nw idx enum data weave px pa py good ord fr norms unique scores rank,
      gh_ms_actual_weave_bad Z real idx nw enum data weave px pa py good od pair pair' space' chart branch unpack
        dual pf gate digits⟩

#print axioms gh_ms_node_from_actual_charts
end UltimateL.Intro.RankMarker
