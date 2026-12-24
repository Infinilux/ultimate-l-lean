import UltimateL_WoodinGHSteelAlignedSymmetric
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix

/-! A new-derived-model predicate defined in the symmetric extension
from finite-prefix names and the entire canonical real set has a literal
restriction in the corresponding stage. No Hom property is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The name is constructed before choosing a generic: for each
nice real-name in the actual stage pool, include precisely the prefix
conditions forcing the indicated full-product statement. -/
private noncomputable def ghNewStageRename (k : Nat) : Fin (k+5) → Fin (k+5) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ)))))

private noncomputable def ghNewStageSchema {k : Nat} (φ : Formula 1 (k+1))
    (hc : φ.FreeClosed) : BinarySchema (k+3) :=
  ⟨Definitional.ClosedFormula.of_open
    ((force_code_m φ).rename (ghNewStageRename k))
    ((Definitional.Formula.freeClosed_rename ..).mpr (force_code_closed_l φ hc))⟩

private theorem gh_new_stage_schema {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (P R s p : M.Domain) :
    (ghNewStageSchema φ hc).denote (((ρ.push P).push R).push P) s p ↔
      Forces_d M P R P φ (ρ.push s) p := by
  have eq : (((((ρ.push P).push R).push P).push s).push p).reindex (ghNewStageRename k) =
      fenv_l (ρ.push s) P R P p := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))),rfl⟩
  simp only [ghNewStageSchema,schema_eval,Formula.satisfies_rename,eq,Forces_d,Code_d]

/-- For one fixed formula (which may express that a definable set is an
AD+ witness), form an actual prefix-forcing name for its real-section.
This uses the canonical symmetric-real name's tail homogeneity and the
actual pool of nice names for all reals of the prefix extension. -/
theorem gh_new_stage_section {w A P R r n C S b W d : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I A w W)
    (product : Fp_product_d Z w A P R)
    (name : Rp_name_d Z w A P r)
    (hn : M.mem n w) (stage : Fp_stage_d Z w A n C S b)
    (realName : Rn_d I C S b w d)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i))
    (η : Env (extension_l M Z P R P G) k)
    (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    let E := extension_l M Z P R P G
    let H := fun p => M.mem p C ∧ G p
    let D := extension_l M Z C S C H
    ∃ e : FullMap D E, ∃ D₀ X : D.Domain, ∃ D₁ X₁ : E.Domain,
      Qval_d M C S C H d D₀ ∧ Qval_d M P R P G d D₁ ∧ e.map D₀ = D₁ ∧
      e.map X = X₁ ∧ D.MemberSubset X D₀ ∧
      (∀ y, E.mem y X₁ ↔ E.mem y D₁ ∧ Formula.satisfies (η.push y) φ) := by
  dsimp only
  let E := extension_l M Z P R P G
  let H := fun p => M.mem p C ∧ G p
  let D := extension_l M Z C S C H
  have O := product.order_l Z
  obtain_dep ⟨small,j,ji,jf,keep,base⟩ := stage.stage.extension_l Z product hw hn fa generic
  let e : FullMap D E := ⟨j,ji,jf⟩
  have OD := stage.stage.order_l Z
  have ZE := preserves_zf_l O Z generic
  have ZD := preserves_zf_l OD Z small
  obtain ⟨Q,t,U,data⟩ := realName
  have nb := stage.member
  have sub : M.MemberSubset C P := fun p hp => ((stage.stage.product_read_l Z product hn).1 p).mp hp |>.1
  obtain ⟨D₀,d₀⟩ := name_value_l (R := S) (z := C) (U := H) data.name
  let D₁ := j D₀
  have d₁ := keep D₀ d d₀
  obtain ⟨σ,ns,_,entries⟩ := name_comp_l M Z (ghNewStageSchema φ hc)
    (((ρ.push P).push R).push P) C U (fun s su => data.pool.name_l Z nb su)
  obtain ⟨Y,yv⟩ := name_value_l (R := S) (z := C) (U := H) ns
  let Y' := j Y
  have yv' := keep Y σ yv
  have char {y : D.Domain} (yd : D.mem y D₀) : D.mem y Y ↔ Formula.satisfies (η.push (j y)) φ := by
    constructor
    · intro yy
      obtain ⟨τ,p,tp,pg,vy⟩ := (qval_mem_l OD Z small yv).mp yy
      obtain ⟨tu,pc,forced⟩ := (entries τ p).mp tp
      exact (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
        (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push (j y))
        (Fin.cases (keep y τ vy) values)).mpr ⟨p,pc,pg.2,(gh_new_stage_schema φ hc ρ P R τ p).mp forced⟩
    · intro yes
      obtain ⟨τ,b',tb,bg,vy⟩ := (qval_mem_l OD Z small d₀).mp yd
      obtain ⟨tu,bc,_⟩ := (data.entries τ b').mp tb
      obtain ⟨p,pc,pg,forced⟩ := (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
        (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push (j y))
        (Fin.cases (keep y τ vy) values)).mp yes
      exact (qval_mem_l OD Z small yv).mpr ⟨τ,p,(entries τ p).mpr ⟨tu,pc,(gh_new_stage_schema φ hc ρ P R τ p).mpr forced⟩,⟨pc,pg⟩,vy⟩
  obtainₛ X,xx := ⟪y ∈ D₀ | y ∈ Y⟫ via₀ ZF.modelsKP ZD
  refine ⟨e,D₀,X,D₁,j X,d₀,d₁,rfl,rfl,fun y yx => ((xx y).mp yx).1,fun u => ?_⟩
  constructor
  · intro ux
    obtain ⟨y,yx,rfl⟩ := (jf X u).mp ux
    have hit := (xx y).mp yx
    exact ⟨(jf D₀ _).mpr ⟨y,hit.1,rfl⟩,(char hit.1).mp hit.2⟩
  · rintro ⟨ud,hit⟩
    obtain ⟨y,yd,rfl⟩ := (jf D₀ u).mp ud
    exact (jf X _).mpr ⟨y,(xx y).mpr ⟨yd,(char yd).mpr hit⟩,rfl⟩

#print axioms gh_new_stage_section
end UltimateL.Intro.RankMarker
