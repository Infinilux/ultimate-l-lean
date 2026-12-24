import UBScaleSplitFactor
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {k} {v : Fin k → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite split_packed_query split_packed_query_closed) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
variable {Q Qr D a₀ a : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
variable {Dreal U : M.Domain} (uT : M.mem U T)
    (prod : M.IsCartesianProduct I Dreal w w)
    (pool : ∀ τ, M.mem τ U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b Dreal τ)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
variable {Pbig Rbig κbig : M.Domain}
    (woodin : Woodin_d I δ) (rank : V_d I δ Vδ)
    (carrier : Ct_carrier_d I w Vδ Pbig)
    (order : ∀ p q, Entry_d M p q Rbig ↔ M.mem p Pbig ∧ M.mem q Pbig ∧ Ft_le_d (M:=M) p q)
local_alias "Obig" => ct_order_l Z carrier order
variable {κm μ injP θ Λ rankθ rankΛ alphabet Qm Tm Pool enum charts Codes : M.Domain}
    (δκ : M.mem δ κm) (oκm : M.IsOrdinal κm)
    (inside : M.mem μ κm) (small : M.IsSetInjectionFromTo I injP Pbig μ)
    (θabove : M.mem δ θ) (Λabove : M.mem δ Λ)
    (θreg : M.IsRegularCardinal I θ) (θstrong : M.IsStrongLimitCardinal I θ)
    (Λreg : M.IsRegularCardinal I Λ) (Λstrong : M.IsStrongLimitCardinal I Λ)
    (rθ : V_d I θ rankθ) (rΛ : V_d I Λ rankΛ)
    (cht : Rq_pool_quotients_d Z w alphabet θ Pool Codes charts)
    (high : ∀ U, M.mem U Pool → ∀ D, FilterZF.Maximal_d (ℳ:=M) D U → Ed_complete_d κm D U)
set_option maxHeartbeats 4500000 in
include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order uT prod pool
  δκ oκm inside small θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high in
theorem actual_split_ms_pair_probe_l (host : Nat → M.Domain) (onto : Function.Surjective host)
    {A F S n f g : M.Domain}
    (inj : M.IsSetInjective I enum)
    (product : M.IsCartesianProduct I A w Λ) (fs : Fseq_space_d I w A F) (tree : Tree_d F S)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧
      Rq_complement_node_d w alphabet Qm Tm Pool enum θ charts Λ p)
    (nw : M.mem n w) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (fields : ScaleFields a Λ A F S n f g)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    {A₀ : M.Domain}
    (readA : ∀ x, Fn0_d w w x → (M.mem x A₀ ↔ SplitPackedComparison Z w a x)) :
    ∃ H Y L S₀ S₁, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧ Fseq_space_d I w Y L ∧
      Tree_d L S₀ ∧ Tree_d L S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y L S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w Y L S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w Y L S₀ S₁ := by
  apply steel_native_pair_probe_l C h hw transT OQ qT qrT wT power dT uT prod pool aP aσ woodin rank carrier order host onto
    oκ size positive (A₀:=A₀)
  · intro x real
    exact (readA x real).trans (split_packed_query_truth Z w a x).symm
  · intro G generic
    dsimp only
    intro e π H
    intro gen k' l comm r real
    exact split_packed_factor_correct C (preserves_zfc_l OQ C gen) (preserves_zf_l Obig Z generic)
      k' e l comm hw Λreg.isCardinal.1 product fs tree fields ff gf real
  · intro G generic
    dsimp only
    intro e π j ground copies images x real
    let E := extension_l M Z Pbig Rbig Pbig G
    let ZE := preserves_zf_l Obig Z generic
    let N := ft_structure_l Z order generic
    let ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order generic)
    obtain ⟨b,hb⟩ := generic.inhabited
    have ec a t (chk : Check_d M b a t) : Qval_d M Pbig Rbig Pbig G t (e.map a) := by
      have name := check_name_l M (check_range_l M Z) (generic.proper b hb).1 chk
      obtain ⟨v,val⟩ := name_value_l (R:=Rbig) (z:=Pbig) (U:=G) name
      exact (Gval_d.unique_l Obig Z generic (⟨b,t,hb,chk,val⟩ : Gval_d M Pbig Rbig Pbig G a v)
        (ground a)) ▸ val
    have comp := actual_countable_tower_split_correct C hw woodin rank carrier order generic e ground π copies j images hb ec
      δκ oκm inside small θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high inj product fs tree nodes
      nw ff gf fields x real
    exact (split_packed_query_truth ZE _ _ _).trans (comp.trans (split_packed_query_truth ZN _ _ _).symm)
#print axioms actual_split_ms_pair_probe_l
end UltimateL.HODSeat.UBScaleSource
