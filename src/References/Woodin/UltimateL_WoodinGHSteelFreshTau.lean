import UltimateL_WoodinGHSteelCase1TauTop
import UltimateL_WoodinGHSteelFreshPair
import UltimateL_WoodinGHSteelFreshCover
import UltimateL_WoodinGHSteelFreshBudget
import UltimateL_WoodinGHSteelCase1WoodinTail

/-! In a genuinely fresh small ground, construct the exact Case 1
model comparison from checked high Woodins, a retained measurable
budget, the actual regularized tree sections and universal coverage
for the fixed old signed pairs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse UltimateL.Intro

universe u

private theorem steel_acc_image {M E : Structure.{u}} (j : FullMap M E) {x : M.Domain}
    (h : Acc M.mem x) : Acc E.mem (j.map x) := by
  induction h with
  | intro x pred ih =>
    refine .intro _ (fun y hy => ?_)
    obtain ⟨z,hz,rfl⟩ := (j.full x y).mp hy
    exact ih z hz

private theorem steel_ct_stage_size {M : Structure.{u}} (C : M.Models ZFC)
    {w η : M.Domain} (hw : M.IsOmega w)
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w η)
    (s : Cr_stage_m (ZFC.models_zf_l C) w η) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s.conditions s.height := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨u,_,hu,ad,reg,strong,_,_⟩ := seq.woodin s.index s.height s.edge
  have above : M.mem w s.height := (hu.eq_l Z.1 hw) ▸ ad
  obtain ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I C hw above reg strong s.rank
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z I
    (show M.MemberSubset s.conditions s.set from fun q hq => ((s.carrier q).mp hq).1.1)
  obtain ⟨_,inv⟩ := (show M.Equinumerous I s.height s.set from ⟨f,bf⟩).symm Z I
  exact ZF.exists_compositionInjection Z I incl inv.1

theorem gh_steel_case1_literal_params_image {M E : Structure.{u}} (k : M.Domain → E.Domain)
    (w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u x₀ : M.Domain) :
    k ∘ ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u x₀ =
      ghSteelCase1LiteralParams (k w) (k o) (k f) (k g) (k Q₀) (k X₀) (k T₀)
        (k Q₁) (k X₁) (k T₁) (k u) (k x₀) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))))

section Fresh
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U b : M.Domain} (O : Cond_order_d M P U P)
variable {G} (gen : Generic_d M P U P G) (gb : G b)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l O C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
include gb
variable (j : FullMap M E)
local_alias "k" => j.map

set_option maxHeartbeats 11500000 in
theorem gh_steel_case1_tau_in_fresh_ground
    {w μ limHeight m η W P₀ T o f g a₀ x₀ β R A B κ₀ Q₀ X₀ T₀ U₀ κ₁ Q₁ X₁ T₁ U₁ : M.Domain}
    (jc : ∀ a s, Check_d M b a s → Qval_d M P U P G s (k a))
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (hw : M.IsOmega w) (std : Acc M.mem w) (seq : Wd_sequence_d I w η)
    (fn : M.IsSetFunctionFromTo I η w W)
    (lo : ∀ i d, Rd_entry_d i d η → M.mem d limHeight)
    (lam : M.mem limHeight m) (meas : Measurable_d I m)
    (sizeAt : ∀ i d, Rd_entry_d i d η → ∃ X, V_d I d X ∧ M.mem P X ∧ M.mem U X)
    (μBound : M.mem μ limHeight) (size : M.CardinalLessOrEqual I P μ)
    (φ : HcTwoFormula 0) (ψ : Formula 1 4) (cl : ψ.FreeClosed)
    (fields : GhSteelNativeFields a₀ Q₀ X₀ T₀ Q₁ X₁ T₁ x₀)
    (pairA : GroundPair Z w R A κ₀ Q₀ X₀ T₀ U₀)
    (pairB : GroundPair Z w R B κ₁ Q₁ X₁ T₁ U₁)
    (ord₀ : M.IsOrdinal κ₀) (ord₁ : M.IsOrdinal κ₁)
    (covA : ∀ D S l, M.mem l limHeight → Cond_order_d M D S D → M.CardinalLessOrEqual I D l →
      Cr_force_cover_d (M:=M) D S w Q₀ X₀ T₀ U₀)
    (covB : ∀ D S l, M.mem l limHeight → Cond_order_d M D S D → M.CardinalLessOrEqual I D l →
      Cr_force_cover_d (M:=M) D S w Q₁ X₁ T₁ U₁)
    (accA : Acc M.mem Q₀ ∧ Acc M.mem X₀ ∧ Acc M.mem T₀ ∧ Acc M.mem U₀)
    (accB : Acc M.mem Q₁ ∧ Acc M.mem X₁ ∧ Acc M.mem T₁ ∧ Acc M.mem U₁)
    (zero : ∀ x, ¬ M.mem x o) (idx : Kc_index_d I w f g)
    (xr : Fn0_d w w x₀) (βm : M.mem β m) (βwf : Acc M.mem β)
    (prod : Fp_product_d Z w η P₀ T)
    {r} (name : Rp_name_d ZE (k w) (k η) (k P₀) r)
    (chosen : GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ)
      (k P₀) (k T) (k o) r (k ∘ ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀))
    (u₀ : E.Domain) (ur : Fn0_d (k w) (k w) u₀) :
    Formula.satisfies (⟨fun i => [k w,k a₀,u₀].get i,fun _ => k w⟩ : Env E 3)
      (ghSteelCase1NativeTau_m φ ψ) ↔
    GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ)
      (k P₀) (k T) (k o) r (ghSteelCase1LiteralParams (k w) (k o) (k f) (k g)
        (k Q₀) (k X₀) (k T₀) (k Q₁) (k X₁) (k T₁) u₀ (k x₀)) := by
  have we := image_omega_kp_l k j.inj j.full Z (ZF.modelsKP ZE) hw
  have std' := steel_acc_image j std
  have seq' := gh_steel_checked_high_tail C hw std seq fn
    (fun i d h => by obtain ⟨X,r,p,u⟩ := sizeAt i d h; exact ⟨X,r,p,u,p⟩)
    O gen gb k j.inj j.full jc
  have topμ := meas.1.1.transitive limHeight lam μ μBound
  have m' := gh_steel_fresh_measurable C O gen gb k j.inj j.full jc hw meas topμ size
  obtain ⟨W',rank⟩ := ZF.v_exists_l J ZE m'.1.1
  have gr x := (gval_check_map_l O Z gen gb k jc x (k x)).mpr rfl
  obtain ⟨R',A',pa,sa,_⟩ := gh_steel_fresh_ground_pair C O gen j gr pairA (covA P U μ μBound O size)
  obtain ⟨R'',B',pb,sb,_⟩ := gh_steel_fresh_ground_pair C O gen j gr pairB (covB P U μ μBound O size)
  have rr : R'' = R' := baire_unique_l J ZE.1 pb.1 pa.1
  subst R''
  obtain ⟨S',seed⟩ := seed_exists ZE B' R'
  obtain ⟨v,_,hv,vm,_,_,_⟩ := m'.2
  have wW := ZF.v_ordinal_mem_l J ZE rank ((hv.eq_l ZE.1 we) ▸ vm)
  have rw := ZF.v_function_space_mem_l J ZE rank (m'.regular_l J ZE).isLimitOrdinal
    wW (fun _ h => h) pa.1.2
  have aw := v_subset_mem_l J rank rw sa
  have bw := v_subset_mem_l J rank rw sb
  have bounds i d (h : Rd_entry_d i d (k η)) :
      ∃ i₀ d₀, Rd_entry_d i₀ d₀ η ∧ k i₀ = i ∧ k d₀ = d :=
    image_entry_pull_l (ZF.modelsKP Z) ZE.1 k j.inj j.full h
  have below i d (h : Rd_entry_d i d (k η)) : E.mem d (k m) := by
    obtain ⟨i₀,d₀,ed,_,rfl⟩ := bounds i d h
    exact j.mem.mpr (meas.1.1.transitive limHeight lam d₀ (lo i₀ d₀ ed))
  have coverStage (s : Cr_stage_m ZE (k w) (k η)) :
      Cr_force_cover_d (M:=E) s.conditions s.relation (k w) (k Q₀) (k X₀) (k T₀) (k U₀) ∧
      Cr_force_cover_d (M:=E) s.conditions s.relation (k w) (k Q₁) (k X₁) (k T₁) (k U₁) := by
    obtain ⟨i,d,ed,_,eqd⟩ := bounds s.index s.height s.edge
    obtain ⟨v,_,hv,vd,reg,strong,_,_⟩ := seq.woodin i d ed
    have wd : M.mem w d := (hv.eq_l Z.1 hw) ▸ vd
    have id : M.IsInfiniteCardinal I w d :=
      ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wd)⟩
    obtain ⟨X,rx,hP,_⟩ := sizeAt i d ed
    obtain ⟨a,ad,bd⟩ := ZFC.inaccessible_member_small_l C hw wd reg strong rx hP
    obtain ⟨z,zi⟩ := bd
    obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset ad)
    have pd : M.CardinalLessOrEqual I P d := ZF.exists_compositionInjection Z I zi li
    have ld : M.mem d limHeight := lo i d ed
    have sm : E.CardinalLessOrEqual J s.conditions (k d) :=
      eqd.symm ▸ steel_ct_stage_size CE we seq' s
    have ord := ct_order_l ZE s.carrier s.order
    exact ⟨gh_steel_cover_after_small C O count hw id pd (fun D S o sd => covA D S d ld o sd)
      gen gb k jc _ _ ord sm,
      gh_steel_cover_after_small C O count hw id pd (fun D S o sd => covB D S d ld o sd)
        gen gb k jc _ _ ord sm⟩
  have za x (hx : E.mem x (k o)) : False := by
    obtain ⟨y,hy,_⟩ := (j.full o x).mp hx
    exact zero y hy
  obtain ⟨n,on⟩ := count
  have cnt := extension_countable_l Z (B:=P) (R:=U) (z:=P) (G:=G) n on
  have idx' := Kc_index_d.image_l Z ZE k j.inj j.full hw idx
  have xreal := (rq_fn_image_l Z ZE k j.inj j.full ..).mp xr
  have prod' := prod.ground_image_l Z ZE k j.inj j.full hw we fn
  have c' := (gh_steel_case1_literal_params_image k w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀) ▸ chosen
  exact gh_steel_case1_tau_fixed_schedule CE cnt we seq' below m' rank prod' name φ ψ cl
    (gh_steel_native_fields_image j fields) pa pb
    ((image_ordinal_kp_iff_l k j.inj j.full (ZF.modelsKP Z) (ZF.modelsKP ZE)).mp ord₀)
    ((image_ordinal_kp_iff_l k j.inj j.full (ZF.modelsKP Z) (ZF.modelsKP ZE)).mp ord₁)
    (fun s => (coverStage s).1) (fun s => (coverStage s).2) std'
    ⟨steel_acc_image j accA.1,steel_acc_image j accA.2.1,steel_acc_image j accA.2.2.1,
      steel_acc_image j accA.2.2.2⟩
    ⟨steel_acc_image j accB.1,steel_acc_image j accB.2.1,steel_acc_image j accB.2.2.1,
      steel_acc_image j accB.2.2.2⟩
    rw aw bw sa sb seed idx' ur xreal za (j.mem.mpr βm) (steel_acc_image j βwf) c'

#print axioms gh_steel_case1_tau_in_fresh_ground
end Fresh
end UltimateL.Intro.RankMarker
