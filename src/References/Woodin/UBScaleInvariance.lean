import UBScaleActualTowerTree
import YesMetaZFC.SetTheory.Stationary.SingleTowerReals

/-! Fully closed-formula transfer of the actual tree specification.
The end theorem compares the literal collapse of h(S) with the
checked S. No independent target-tree choice or row-alignment input. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate TreeSpec / treeSpec_m (w Λ A F S P Q T Pool enum θ charts) in M :=
  ⟪(∀ p, p ∈ A ↔ ∃ a ∈ w, ∃ b ∈ Λ, kpair0_sat_l(p,a,b)) ∧
    (∀ p, p ∈ F ↔ ∃ k ∈ w, fn0_sat_l(k,A,p)) ∧
    (∀ p, p ∈ S ↔ p ∈ F ∧ Rq_complement_node_d(w,P,Q,T,Pool,enum,θ,charts,Λ,p)) ∧
    ∀ t t' i, rd_entry0_sat_l(t,i,enum) → rd_entry0_sat_l(t',i,enum) →
      Formula.satisfies_extensionalEq_iff_eq(t,t')⟫

section Spec
variable {M N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
variable (h : M.Domain → N.Domain) (el : ModelElementary h)
include Z W el in
private theorem elementary_tree_spec {w Λ A F S P Q T Pool enum θ charts : M.Domain}
    (spec : TreeSpec w Λ A F S P Q T Pool enum θ charts) :
    TreeSpec (h w) (h Λ) (h A) (h F) (h S) (h P) (h Q) (h T)
      (h Pool) (h enum) (h θ) (h charts) := by
  let ρ : Env M 12 := ⟨fun i => [w,Λ,A,F,S,P,Q,T,Pool,enum,θ,charts].get i,fun _ => w⟩
  let φ := treeSpec_m (.bound (0:Fin 12)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
  have cl : φ.FreeClosed := by apply treeSpec_m_freeClosed <;> rfl
  exact (treeSpec_sat_l W.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((treeSpec_sat_l Z.1 ρ ..).mpr spec))
end Spec

section Tower
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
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
theorem actual_countable_tower_ms_invariance {A F S : M.Domain}
    (inj : M.IsSetInjective I enum)
    (prod : M.IsCartesianProduct I A w Λ) (fs : Fseq_space_d I w A F)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧
      Rq_complement_node_d w alphabet Q T Pool enum θ charts Λ p) :
    e.map S=π.map (h S) := by
  have points a (ha : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier a).mp (gen.proper a ha).1 |>.1
    exact stat.2.2.1
  have el : ModelElementary h := by
    intro d φ free ρ
    exact (ft_project_elementary_l C hw rank (Ct_carrier_d.refines_l I carrier)
      order gen φ free ρ (image_env_l h ρ) (fun i => images (ρ.bound i))).symm
  obtain ⟨p,_,_,pc,u,wu,hu,fixu,fixn,_,_⟩ :=
    ct_reals_l C hw woodin rank carrier order gen e.map e.inj e.full ground
  have same : ∀ x, π.map x=p x := fun x =>
    Ct_copy_d.unique_l C order gen e.map ZE (copies x) (pc x)
  have w' := (ft_image_eq_l Z order gen points (images w) wu).mpr rfl
  have hwN : N.IsOmega (h w) := w'.symm ▸ hu
  have fixw : e.map w=π.map (h w) := ((same (h w)).trans (w'.symm ▸ fixu)).symm
  have naturals : ∀ n, M.mem n w → e.map n=π.map (h n) := fun n nw =>
    ((same (h n)).trans (fixn n (h n) nw (images n))).symm
  have hwE := image_omega_l (hEN:=ZE.1) e.map e.inj e.full Z (internal_foundation_l O Z gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e.map w))
  have wδ : M.mem w δ := by
    obtain ⟨v,_,hv,vd,_,_,_,_⟩ := woodin
    have eq := Z.1.eq_of_same_members v w (fun a => ⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩)
    exact eq ▸ vd
  have fixθ := countable_tower_inaccessible_fixed C hw woodin rank carrier order gen e ground π copies
    θabove (θreg.isCardinal.1.transitive δ θabove w wδ) θreg θstrong rθ wδ (images θ)
  have fixΛ := countable_tower_inaccessible_fixed C hw woodin rank carrier order gen e ground π copies
    Λabove (Λreg.isCardinal.1.transitive δ Λabove w wδ) Λreg Λstrong rΛ wδ (images Λ)
  have spec : TreeSpec w Λ A F S alphabet Q T Pool enum θ charts := by
    refine ⟨prod,?_,nodes,inj⟩
    intro p
    exact (fs p).trans (exists_congr fun k => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩)
  obtain ⟨prod',fs',nodes',inj'⟩ := elementary_tree_spec Z ZN h el spec
  have fs'' : Fseq_space_d IN (h w) (h A) (h F) := by
    intro p
    exact (fs' p).trans (exists_congr fun k => and_congr_right fun _ =>
      ⟨fn0_function_l (ZF.modelsKP ZN),fn0_of_function_l (ZF.modelsKP ZN)⟩)
  exact actual_tower_weak_ms_tree_equal C hw woodin rank carrier order gen
    e ground π copies h images el hb ec δκ oκ inside small fixθ cht high hwN hwE fixw fixΛ.symm naturals
    inj' prod prod' fs fs'' nodes nodes'

#print axioms actual_countable_tower_ms_invariance
end Tower
end UltimateL.HODSeat.UBScaleSource

