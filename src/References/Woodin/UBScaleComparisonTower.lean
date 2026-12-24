import UBScaleLexAbsolute

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate ComparisonFrame / comparisonFrame_m (w Λ A F S) in M :=
  ⟪(∀ p, p ∈ A ↔ ∃ a ∈ w, ∃ b ∈ Λ, kpair0_sat_l(p,a,b)) ∧
    (∀ p, p ∈ F ↔ ∃ k ∈ w, fn0_sat_l(k,A,p)) ∧
    (∀ p ∈ S, p ∈ F) ∧ ∀ p ∈ S, ∀ q ∈ F, q ⊆ p → q ∈ S⟫

section Frames
variable {N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
variable (h : M.Domain → N.Domain) (el : ModelElementary h)
include Z W el in
private theorem frame_elementary {w Λ A F S : M.Domain}
    (fr : ComparisonFrame w Λ A F S) :
    ComparisonFrame (h w) (h Λ) (h A) (h F) (h S) := by
  let ρ : Env M 5 := ⟨fun i => [w,Λ,A,F,S].get i,fun _ => w⟩
  let φ := comparisonFrame_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have cl : φ.FreeClosed := by apply comparisonFrame_m_freeClosed <;> rfl
  exact (comparisonFrame_sat_l W.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((comparisonFrame_sat_l Z.1 ρ ..).mpr fr))
end Frames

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
theorem actual_countable_tower_scale_correct {A F S : M.Domain}
    (inj : M.IsSetInjective I enum)
    (prod : M.IsCartesianProduct I A w Λ) (fs : Fseq_space_d I w A F) (tree : Tree_d F S)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧
      Rq_complement_node_d w alphabet Q T Pool enum θ charts Λ p) :
    ∀ n x y : E.Domain, E.mem n (e.map w) → Fn0_d (e.map w) (e.map w) x →
      Fn0_d (e.map w) (e.map w) y →
      ∃ n' x' y' : N.Domain,
        π.map n'=n ∧ π.map x'=x ∧ π.map y'=y ∧
        (ScaleComparison ZE (e.map w) (e.map Λ) (e.map A) (e.map F) (e.map S) n x y ↔
          ScaleComparison ZN (h w) (h Λ) (h A) (h F) (h S) n' x' y') := by
  have points a (ha : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier a).mp (gen.proper a ha).1 |>.1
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
  have hwN : N.IsOmega (h w) := w'.symm ▸ hu
  have fixw : π.map (h w)=e.map w := (same (h w)).trans (w'.symm ▸ fixu)
  have hwE := image_omega_l (hEN:=ZE.1) e.map e.inj e.full Z (internal_foundation_l O Z gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e.map w))
  have wδ : M.mem w δ := by
    obtain ⟨v,_,hv,vd,_,_,_,_⟩ := woodin
    have eq := Z.1.eq_of_same_members v w (fun a => ⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩)
    exact eq ▸ vd
  have fixΛ := countable_tower_inaccessible_fixed C hw woodin rank carrier order gen e ground π copies
    Λabove (Λreg.isCardinal.1.transitive δ Λabove w wδ) Λreg Λstrong rΛ wδ (images Λ)
  have fixS := actual_countable_tower_ms_invariance C hw woodin rank carrier order gen e ground π copies
    h images hb ec δκ oκ inside small θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high inj prod fs nodes
  have spec : ComparisonFrame w Λ A F S := by
    refine ⟨prod,?_,tree.1,tree.2⟩
    intro p
    exact (fs p).trans (exists_congr fun k => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩)
  obtain ⟨prod',fs',tree'⟩ := frame_elementary Z ZN h el spec
  have fs'' : Fseq_space_d IN (h w) (h A) (h F) := by
    intro p
    exact (fs' p).trans (exists_congr fun k => and_congr_right fun _ =>
      ⟨fn0_function_l (ZF.modelsKP ZN),fn0_of_function_l (ZF.modelsKP ZN)⟩)
  have ep := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full prod
  have prodN : N.IsCartesianProduct IN (h A) (h w) (h Λ) := prod'
  have pp := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE))
    π.map π.inj π.full prodN
  have fixA : π.map (h A)=e.map A := ZE.1.eq_of_same_members _ _ (by
    intro z; rw [pp z,ep z,fixw,fixΛ])
  have ef := image_fseq_l Z ZE e.map e.inj e.full hw hwE fs
  have pg := image_fseq_l ZN ZE π.map π.inj π.full hwN (fixw.symm ▸ hwE) fs''
  have fixF : π.map (h F)=e.map F := ZE.1.eq_of_same_members _ _ (by
    intro z; rw [pg z,ef z,fixw,fixA])
  have ordΛN := (checked_ordinal ZN ZE π (h Λ)).mpr (fixΛ.symm ▸
    (checked_ordinal Z ZE e Λ).mp Λreg.isCardinal.1)
  intro n x y nw fx fy
  obtain ⟨n',_,nn⟩ := (π.full (h w) n).mp (fixw.symm ▸ nw)
  obtain ⟨x',fx',xx⟩ := (reals x).mp fx
  obtain ⟨y',fy',yy⟩ := (reals y).mp fy
  have fxN : Fn0_d (h w) (h w) x' := w'.symm ▸ fx'
  have fyN : Fn0_d (h w) (h w) y' := w'.symm ▸ fy'
  have comp := (scale_comparison_checked_absolute ZE π CN hwN (fixw.symm ▸ hwE)
    ordΛN prodN fs'' tree' (fn0_function_l (ZF.modelsKP ZN) fxN)
      (fn0_function_l (ZF.modelsKP ZN) fyN) (n:=n')).symm
  refine ⟨n',x',y',nn,(same x').trans xx,(same y').trans yy,?_⟩
  rw [fixw,fixΛ,fixA,fixF,←fixS,nn,(same x').trans xx,(same y').trans yy] at comp
  exact comp

#print axioms actual_countable_tower_scale_correct
end Tower
end UltimateL.HODSeat.UBScaleSource

