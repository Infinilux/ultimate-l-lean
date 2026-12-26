import UltimateL_WoodinGHSteelCase1RawTheta
import UltimateL_WoodinGHSteelCase1NativeQuery
import UltimateL_WoodinGHSteelDenseQueryTransport

/-! Steel Case 1: ordinary native τ is read by the symmetric product's
actual top-condition decision. The first-stage fact is the closed
assertion for the same chosen ψ, not an assumed cross-forcing truth. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
variable (a : GhSteelMatchedSymmetricCollapse C h)
local_alias "H" => extension_l M Z a.carrier a.order a.carrier a.collapse
local_alias "ZH" => preserves_zf_l (a.product.order_l Z) Z a.gen
local_alias "IH" => kp_pair_l (ZF.modelsKP ZH)

def ghSteelCase1LiteralParams (w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u x₀ : M.Domain) :
    Fin 12 → M.Domain :=
  fun i => [w,o,f,g,Q₀,X₀,T₀,Q₁,X₁,T₁,u,x₀].get i

/-- One fixed internal height schedule gives the same checked-top
decision regardless of how the actual relation graph was constructed. -/
theorem gh_steel_checked_top_products_congr {w η o P Q R T r s : M.Domain}
    (p : Fp_product_d Z w η P R) (q : Fp_product_d Z w η Q T)
    (rn : Rp_name_d Z w η P r) (sn : Rp_name_d Z w η Q s)
    (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    {n : Nat} (χ : Formula 1 (n+11)) (params : Fin (n+10) → M.Domain) :
    GhSteelCheckedTop χ P R o r params ↔ GhSteelCheckedTop χ Q T o s params := by
  have eqP : P = Q := Z.1.eq_of_same_members _ _ (fun x => (p.conditions x).trans (q.conditions x).symm)
  subst Q
  have eqN : r = s := rn.unique_l Z sn
  subst s
  have rel (x y : M.Domain) (_hx : M.mem x P) (_hy : M.mem y P) :
      Entry_d M x y R ↔ Entry_d M x y T :=
    (p.order x y).trans (q.order x y).symm
  have top := (p.empty_top_l Z hw empty).1
  refine exists_congr fun names => and_congr_right (fun cn => ?_)
  let ρ : Env M (n+11) := ⟨Fin.cases r names,fun _ => r⟩
  have nn : Name_d M P r := rn.name
  have nti (t : Term (n+11)) : Name_d M P (t.eval ρ) := by
    cases t with
    | free _ => exact nn
    | bound i => exact Fin.cases nn (fun j => check_name_l M (check_range_l M Z) top (cn j)) i
  exact forces_order_l rel Z χ ρ nti o top

set_option maxHeartbeats 15000000 in
theorem gh_steel_case1_native_tau_top
    {R A B S o f g a₀ u₀ x₀ β κ₀ Q₀ X₀ T₀ U₀ κ₁ Q₁ X₁ T₁ U₁ : M.Domain}
    (φ : HcTwoFormula 0) (ψ : Formula 1 4) (cl : ψ.FreeClosed)
    (fields : GhSteelNativeFields a₀ Q₀ X₀ T₀ Q₁ X₁ T₁ x₀)
    (pairA : GroundPair Z w R A κ₀ Q₀ X₀ T₀ U₀)
    (pairB : GroundPair Z w R B κ₁ Q₁ X₁ T₁ U₁)
    (ord₀ : M.IsOrdinal κ₀) (ord₁ : M.IsOrdinal κ₁)
    (coverA : ∀ s : Cr_stage_m Z w η,
      Cr_force_cover_d (M:=M) s.conditions s.relation w Q₀ X₀ T₀ U₀)
    (coverB : ∀ s : Cr_stage_m Z w η,
      Cr_force_cover_d (M:=M) s.conditions s.relation w Q₁ X₁ T₁ U₁)
    (std : Acc M.mem w)
    (accA : Acc M.mem Q₀ ∧ Acc M.mem X₀ ∧ Acc M.mem T₀ ∧ Acc M.mem U₀)
    (accB : Acc M.mem Q₁ ∧ Acc M.mem X₁ ∧ Acc M.mem T₁ ∧ Acc M.mem U₁)
    (rW : M.mem R W) (aW : M.mem A W) (bW : M.mem B W)
    (subA : M.MemberSubset A R) (subB : M.MemberSubset B R)
    (seed : Seed B R S) (idx : Kc_index_d I w f g)
    (uReal : Fn0_d w w u₀) (xReal : Fn0_d w w x₀)
    (zero : ∀ x, ¬ M.mem x o) (small : M.mem β m) (wf : Acc M.mem β)
    (chosen : GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ)
      a.carrier a.order o a.σ (ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀)) :
    Formula.satisfies (⟨fun i => [w,a₀,u₀].get i,fun _ => w⟩ : Env M 3) (ghSteelCase1NativeTau_m φ ψ) ↔
      GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ)
        a.carrier a.order o a.σ (ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u₀ x₀) := by
  let pts : Fin 2 → M.Domain := Fin.cases u₀ (fun _ => x₀)
  obtain ⟨r,posA,_,posB,_⟩ := gh_case1_build_aligned_rows C h a pts pairA pairB coverA coverB std
    accA accB rW aW bW subA subB seed idx (Fin.cases uReal (fun _ => xReal))
  let k := a.k.map
  let chosenArgs := ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀
  let args := ghSteelCase1LiteralParams w o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u₀ x₀
  let σ := ghSteelCase1CheckedEnv (n:=2) a.collapseReals k args
  let ξ := ghSteelCase1CheckedEnv (n:=2) a.collapseReals k chosenArgs
  have noe : ∀ x, ¬ H.mem x (k o) := by
    intro x hx
    obtain ⟨t,ht,_⟩ := (a.k.full o x).mp hx
    exact zero t ht
  have oe : r.o₁ = k o := ZH.1.eq_of_same_members _ _ (fun x =>
    ⟨fun hx => (r.emptySym x hx).elim,fun hx => (noe x hx).elim⟩)
  have chosenSat := (gh_steel_checked_top_truth (n:=2) Z h.omega h.heights a.product a.name zero
    (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ) (gh_steel_case1_symmetric_chosen_closed φ ψ cl)
    chosenArgs a.gen k a.ordinaryChecked a.value).mp chosen
  obtain ⟨AA,BB,SS,sa,sb,sd,first,_⟩ := (gh_steel_case1_symmetric_chosen_sat ZH φ ψ ξ).mp chosenSat
  have eA : AA = r.A₁ := ZH.1.eq_of_same_members _ _ (fun x => (sa x).trans (posA x).symm)
  have eB : BB = r.B₁ := ZH.1.eq_of_same_members _ _ (fun x => (sb x).trans (posB x).symm)
  subst AA
  subst BB
  have eS : SS = r.S₁ := sd.unique ZH r.seedSym
  subst SS
  have saved : GhSteelSelectedFirstStage φ (r.symEnv C h a) (k β) := by
    change GhSteelSelectedFirstStage φ
      (ghCase1SelectedEnv r.A₁ r.B₁ a.collapseReals (k w) r.S₁ r.o₁ (k f) (k g) (k ∘ pts)) (k β)
    rw [oe]
    exact first
  have selected := gh_case1_ordinary_theta_iff C h a r pairA.1 φ ψ cl std small wf saved
  have groundA : GhSteelNativeProjection Z w Q₀ X₀ T₀ R A := by
    intro x
    have xr (hx : M.mem x R) : Fn0_d w w x :=
      fn0_of_function_l (ZF.modelsKP Z) ((pairA.1.2 x).mp hx)
    exact ⟨fun xa => ⟨subA x xa,(pairA.2.2.2.2.2 x (xr (subA x xa))).1.mpr xa⟩,
      fun ⟨hx,ht⟩ => (pairA.2.2.2.2.2 x (xr hx)).1.mp ht⟩
  have groundB : GhSteelNativeProjection Z w Q₁ X₁ T₁ R B := by
    intro x
    have xr (hx : M.mem x R) : Fn0_d w w x :=
      fn0_of_function_l (ZF.modelsKP Z) ((pairB.1.2 x).mp hx)
    exact ⟨fun xa => ⟨subB x xa,(pairB.2.2.2.2.2 x (xr (subB x xa))).1.mpr xa⟩,
      fun ⟨hx,ht⟩ => (pairB.2.2.2.2.2 x (xr hx)).1.mp ht⟩
  have read := gh_steel_case1_native_tau_read Z φ ψ (u:=u₀) fields pairA.1
    ⟨κ₀,ord₀,pairA.2.1,pairA.2.2.1,pairA.2.2.2.1⟩
    ⟨κ₁,ord₁,pairB.2.1,pairB.2.2.1,pairB.2.2.2.1⟩ groundA groundB seed
  have ordinaryRow : (⟨fun i => [A,R,w,S,A,B,u₀,x₀].get i,fun _ => w⟩ : Env M 8).bound =
      (ghCase1OrdinaryEnv A B R w S pts).bound := funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))
  let query := ghSteelSelectedFirstRead_m (n:=4) φ ψ
  have qcl : query.FreeClosed := gh_steel_selected_first_read_closed φ ψ cl
  have row : (ghSteelCase1ReadEnv σ r.A₁ r.B₁ r.S₁).bound = (r.symEnv C h a).bound := funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases oe.symm
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0))))))))))))
  have symEq : Formula.satisfies σ (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ) ↔
      Formula.satisfies (r.symEnv C h a) query := by
    refine (gh_steel_case1_symmetric_query_sat ZH φ ψ σ).trans ?_
    constructor
    · rintro ⟨A',B',S',ha,hb,hs,value⟩
      have eqA : A' = r.A₁ := ZH.1.eq_of_same_members _ _ (fun x => (ha x).trans (posA x).symm)
      have eqB : B' = r.B₁ := ZH.1.eq_of_same_members _ _ (fun x => (hb x).trans (posB x).symm)
      subst A'
      subst B'
      have eqS : S' = r.S₁ := hs.unique ZH r.seedSym
      subst S'
      exact (Formula.closed_env_l query qcl row).mp value
    · intro v
      exact ⟨r.A₁,r.B₁,r.S₁,posA,posB,r.seedSym,(Formula.closed_env_l query qcl row).mpr v⟩
  have toTop := gh_steel_checked_top_truth (n:=2) Z h.omega h.heights a.product a.name zero
    (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ) (gh_steel_case1_symmetric_query_closed φ ψ cl)
    args a.gen k a.ordinaryChecked a.value
  exact read.trans ((Formula.closed_env_l _ (hcFirstRead_closed φ ψ cl) ordinaryRow).trans
    (selected.trans (symEq.symm.trans toTop.symm)))

set_option maxHeartbeats 5500000 in
/-- Build the native raw tower and matching symmetric product from the
fixed literal cofinal schedule. The two compared models and chart are
outputs, not hypothetical matching-extension assumptions. -/
theorem gh_steel_case1_tau_fixed_schedule
    {wr height W₀ η₀ P₀ T Pname R A B S o f g a₀ u₀ x₀ β
      κ₀ Q₀ X₀ T₀ U₀ κ₁ Q₁ X₁ T₁ U₁ : M.Domain}
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    (hw : M.IsOmega wr) (seq : Wd_sequence_d I wr η₀)
    (under : ∀ i δ, Rd_entry_d i δ η₀ → M.mem δ height)
    (meas : Measurable_d I height) (rank : V_d I height W₀)
    (prod : Fp_product_d Z wr η₀ P₀ T) (name : Rp_name_d Z wr η₀ P₀ Pname)
    (φ : HcTwoFormula 0) (ψ : Formula 1 4) (cl : ψ.FreeClosed)
    (fields : GhSteelNativeFields a₀ Q₀ X₀ T₀ Q₁ X₁ T₁ x₀)
    (pairA : GroundPair Z wr R A κ₀ Q₀ X₀ T₀ U₀)
    (pairB : GroundPair Z wr R B κ₁ Q₁ X₁ T₁ U₁)
    (ord₀ : M.IsOrdinal κ₀) (ord₁ : M.IsOrdinal κ₁)
    (coverA : ∀ s : Cr_stage_m Z wr η₀,
      Cr_force_cover_d (M:=M) s.conditions s.relation wr Q₀ X₀ T₀ U₀)
    (coverB : ∀ s : Cr_stage_m Z wr η₀,
      Cr_force_cover_d (M:=M) s.conditions s.relation wr Q₁ X₁ T₁ U₁)
    (std : Acc M.mem wr)
    (accA : Acc M.mem Q₀ ∧ Acc M.mem X₀ ∧ Acc M.mem T₀ ∧ Acc M.mem U₀)
    (accB : Acc M.mem Q₁ ∧ Acc M.mem X₁ ∧ Acc M.mem T₁ ∧ Acc M.mem U₁)
    (rW : M.mem R W₀) (aW : M.mem A W₀) (bW : M.mem B W₀)
    (subA : M.MemberSubset A R) (subB : M.MemberSubset B R)
    (seed : Seed B R S) (idx : Kc_index_d I wr f g)
    (ur : Fn0_d wr wr u₀) (xr : Fn0_d wr wr x₀)
    (zero : ∀ x, ¬ M.mem x o) (sm : M.mem β height) (wf : Acc M.mem β)
    (chosen : GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ)
      P₀ T o Pname (ghSteelCase1LiteralParams wr o f g Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀)) :
    Formula.satisfies (⟨fun i => [wr,a₀,u₀].get i,fun _ => wr⟩ : Env M 3) (ghSteelCase1NativeTau_m φ ψ) ↔
      GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ)
        P₀ T o Pname (ghSteelCase1LiteralParams wr o f g Q₀ X₀ T₀ Q₁ X₁ T₁ u₀ x₀) := by
  obtain ⟨enum,onto⟩ := count
  obtain ⟨P,U,b,V,K,L,α,G,h,_⟩ :=
    steel_build_native_height_chart C enum onto hw seq under meas rank pairA.1
  have inc i j δ ε (hs : M.SuccessorOf j i) (id : Rd_entry_d i δ η₀) (je : Rd_entry_d j ε η₀) :=
    seq.increasing i j δ ε hs.predecessor_mem id je
  obtain ⟨a⟩ := gh_steel_match_symmetric_collapse C h enum onto std inc meas
  have chooseChart := (gh_steel_checked_top_products_congr C prod a.product name a.name hw zero
    (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ) _).mp chosen
  have read := gh_steel_case1_native_tau_top C h a φ ψ cl fields pairA pairB ord₀ ord₁ coverA coverB
    std accA accB rW aW bW subA subB seed idx ur xr zero sm wf chooseChart
  refine read.trans (gh_steel_checked_top_products_congr C a.product prod a.name name hw zero
    (ghSteelCase1SymmetricQuery_m (n:=2) φ ψ) _)

#print axioms gh_steel_case1_tau_fixed_schedule
#print axioms gh_steel_case1_native_tau_top
end UltimateL.Intro.RankMarker
