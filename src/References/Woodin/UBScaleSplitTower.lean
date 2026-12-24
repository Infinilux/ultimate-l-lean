import UBScaleSplitAbsolute
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
section Tower
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l Z carrier order
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
    (π : CheckedMap N E) (copies : ∀ p, Ct_copy_d C order gen e.map p (π.map p))
    (h : M.Domain → N.Domain) (images : ∀ a, Ft_image_d Z order gen a (h a))
    (hb : J b) (ec : ∀ a t, Check_d M b a t → Qval_d M P R P J t (e.map a))

variable {κ μ k θ Λ rankθ rankΛ alphabet Q T Pool enum charts Codes : M.Domain}
    (δκ : M.mem δ κ) (oκ : M.IsOrdinal κ)
    (inside : M.mem μ κ) (small : M.IsSetInjectionFromTo I k P μ)
    (θabove : M.mem δ θ) (Λabove : M.mem δ Λ)
    (θreg : M.IsRegularCardinal I θ) (θstrong : M.IsStrongLimitCardinal I θ)
    (Λreg : M.IsRegularCardinal I Λ) (Λstrong : M.IsStrongLimitCardinal I Λ)
    (rθ : V_d I θ rankθ) (rΛ : V_d I Λ rankΛ)
    (cht : Rq_pool_quotients_d Z w alphabet θ Pool Codes charts)
    (high : ∀ U, M.mem U Pool → ∀ D, FilterZF.Maximal_d (ℳ:=M) D U → Ed_complete_d κ D U)

include C hw woodin rank carrier order gen e ground π copies h images hb ec δκ oκ inside small θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high in
theorem actual_countable_tower_split_correct {A F S : M.Domain}
    (inj : M.IsSetInjective I enum)
    (prod : M.IsCartesianProduct I A w Λ) (fs : Fseq_space_d I w A F) (tree : Tree_d F S)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧
      Rq_complement_node_d w alphabet Q T Pool enum θ charts Λ p) :
    ∀ {a n f g : M.Domain}, M.mem n w → Fn0_d w w f → Fn0_d w w g →
    ScaleFields a Λ A F S n f g → ∀ r : N.Domain, Fn0_d (h w) (h w) r →
      (SplitPackedComparison ZE (e.map w) (e.map a) (π.map r) ↔
        SplitPackedComparison ZN (h w) (h a) r) := by
  intro a n f g nw ff gf fields r real
  have points a (aJ : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier a).mp (gen.proper a aJ).1).1
    exact stat.2.2.1
  have el : ModelElementary h := by
    intro d φ free ρ
    exact (ft_project_elementary_l C hw rank (Ct_carrier_d.refines_l I carrier)
      order gen φ free ρ (image_env_l h ρ) (fun i => images (ρ.bound i))).symm
  obtain ⟨p,_,_,pc,u,wu,hu,fixu,fixn,reals,_⟩ :=
    ct_reals_l C hw woodin rank carrier order gen e.map e.inj e.full ground
  have same : ∀ x, π.map x=p x := fun x =>
    Ct_copy_d.unique_l C order gen e.map ZE (copies x) (pc x)
  have w' := (ft_image_eq_l Z order gen points (images w) wu).mpr rfl
  have fixw : π.map (h w)=e.map w := (same (h w)).trans (w'.symm ▸ fixu)
  have fixdigit (i : M.Domain) (iw : M.mem i w) : π.map (h i)=e.map i :=
    (same (h i)).trans (fixn i (h i) iw (images i))
  have fixf := fixed_real_from_fixed_digits C ZN ZE h el π e fixw fixdigit ff
  have fixg := fixed_real_from_fixed_digits C ZN ZE h el π e fixw fixdigit gf
  have ffN := scale_fn_elementary Z ZN h el ff
  have gfN := scale_fn_elementary Z ZN h el gf
  have ffE := fn0_of_function_l (ZF.modelsKP ZE) (checked_function Z ZE e (fn0_function_l (ZF.modelsKP Z) ff))
  have gfE := fn0_of_function_l (ZF.modelsKP ZE) (checked_function Z ZE e (fn0_function_l (ZF.modelsKP Z) gf))
  obtain ⟨x,y,dec⟩ := split_decode_exists ZN ffN gfN real
  have decE := split_decode_checked ZN ZE π dec
  rw [fixw,fixf,fixg] at decE
  have comp := actual_countable_tower_scale_correct C hw woodin rank carrier order gen e ground π copies
    h images hb ec δκ oκ inside small θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high inj prod fs tree nodes
    (e.map n) (π.map x) (π.map y) (e.mem.mpr nw) decE.2.1 decE.2.2.1
  obtain ⟨n',x',y',nn,xx,yy,hi⟩ := comp
  have en : n'=h n := π.inj (nn.trans (fixdigit n nw).symm)
  obtain rfl := π.inj xx
  obtain rfl := π.inj yy
  subst n'
  exact (split_packed_comparison_read ZE (scale_fields_checked e fields) ffE gfE decE).trans
    (hi.trans (split_packed_comparison_read ZN (scale_fields_elementary Z ZN h el fields) ffN gfN dec).symm)
#print axioms actual_countable_tower_split_correct
end Tower
end UltimateL.HODSeat.UBScaleSource
