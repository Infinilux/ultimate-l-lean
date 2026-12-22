import UltimateL_PrelimDefinable
import YesMetaZFC.Model.SetTheory.ProjectLevy
import UltimateL_PrelimChoose
import YesMetaZFC.SetTheory.Collapse.Sigma1Bound
import YesMetaZFC.SetTheory.RankImage
import YesMetaZFC.Model.SetTheory.LevyReflection

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l z
local notation "K" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
variable {ω κ μ α X V A : M.Domain} {n : Nat}

/-- Small transitive parameter support for arbitrary closed Σ₁ formulas.
First reflect the particular formula, take a small elementary submodel,
collapse while fixing the parameters, then use Σ₁ ascent. -/
theorem small_sigma1 (hw : M.IsOmega ω)
    (card : M.IsCardinal J μ) (above : M.mem ω μ) (rank : V_d J μ V)
    (tr : M.TransitiveSet A) (size : ∃ γ, M.mem γ μ ∧ M.CardinalLessOrEqual J A γ)
    (ne : Nonempty {x // M.mem x V})
    (φ : Formula 1 n) (closed : φ.FreeClosed) (sig : φ.IsSigma1)
    (ρ : Env (rt_model_l V ne) n) (ha : ∀ i, M.mem (ρ.bound i).val A)
    (big : Formula.satisfies (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) φ) :
    Formula.satisfies ρ φ := by
  obtain ⟨γ,lt,g,hg⟩ := size
  obtain ⟨ν,cut,inf,_,i,hi⟩ := ZF.common_cardinal_l J Z card.1 above above lt
  have av := ZF.exists_compositionInjection Z J hg hi
  obtain ⟨α,U,u,_,au,ref⟩ := ZF.lr_reflect_l J Z φ closed A
  have tu := v_transitive_l J u
  obtain ⟨c,R,model,mem⟩ := smdl_membership_l J Z ⟨A,au⟩
  obtain ⟨D,d,S,sub,ad,dv,elem⟩ := selem_hull_bound_l J z hw inf model (tu.memberSubset au) av
  have h := selem_sigma1_sub_l J Z hw ⟨model,mem⟩ sub elem
  have subm := smem_sub_l J ⟨model,mem⟩ sub
  obtain ⟨B,F,tb,iso,image⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    (h.extensional_l z.1 tu)
  have fixed (a) (aA : M.mem a A) : M.mem a B ∧ Rd_entry_d a a F := by
    obtain ⟨b,hb,ab⟩ := iso.function.2.1 a (ad a aA)
    have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) tr ad
      (tr.memberSubset aA) ((image a b).mp ab).2
    subst b
    exact ⟨hb,ab⟩
  have bn := iso.nonempty_l h.nonempty
  obtain ⟨defaultD⟩ := h.nonempty
  let defaultB := Classical.choice bn
  let τ : Env (rt_model_l D h.nonempty) n :=
    ⟨fun j => ⟨(ρ.bound j).val,ad _ (ha j)⟩,fun _ => defaultD⟩

  let ξ : Env (smdl_structure_l J (R:=R) model.2.1) n :=
    ⟨fun j => ⟨(ρ.bound j).val,tu _ au _ (ha j)⟩,fun _ => ⟨A,au⟩⟩
  let ζ : Env (rt_model_l B bn) n :=
    ⟨fun j => ⟨(ρ.bound j).val,(fixed _ (ha j)).1⟩,fun _ => defaultB⟩
  have up := (lr_model_l J model mem tu φ closed ref
    (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) ξ (fun _ => rfl)).mp big
  let τ' : Env (smdl_structure_l J (R:=S) sub.target.2.1) n := ⟨τ.bound,τ.free⟩
  have down := (selem_source_l J Z hw sub elem φ closed ξ τ' (fun _ => rfl)).mp up
  have ds := (smem_formula_l J subm h.nonempty φ τ).mpr down
  have moved := (iso.formula_l h.nonempty bn φ closed τ ζ (fun j => (fixed _ (ha j)).2)).mp ds
  obtain ⟨e,he⟩ := ZF.exists_inclusionInjection Z J (source := B) (target := B) (fun _ hx => hx)
  obtain ⟨l,hl⟩ := iso.pull_injection_l K he
  obtain ⟨m,hm⟩ := dv
  have bv := ZF.rk_transitive_bound_l J Z tb card cut
    (ZF.exists_compositionInjection Z J hl hm) rank

  let inc : (rt_model_l B bn).Domain → (rt_model_l V ne).Domain :=
    fun x => ⟨x.val,bv _ x.property⟩
  have inj : Function.Injective inc := fun _ _ eq => Subtype.ext (congrArg (fun t : (rt_model_l V ne).Domain => t.val) eq)
  have full : ∀ a y, (rt_model_l V ne).mem y (inc a) ↔
      ∃ x, (rt_model_l B bn).mem x a ∧ inc x = y := by
    intro a y
    refine ⟨fun hy => ⟨⟨y.val,tb _ a.property y.val hy⟩,hy,rfl⟩,?_⟩
    rintro ⟨x,hx,rfl⟩
    exact hx
  have outer := sigma1_image_up_l (M:=rt_model_l B bn) (N:=rt_model_l V ne) inc inj full sig ζ moved
  exact (Formula.closed_env_l _ closed
    (ρ:=image_env_l (M:=rt_model_l B bn) (N:=rt_model_l V ne) inc ζ)
    (η:=ρ) (funext fun _ => Subtype.ext rfl)).mp outer

/-- Strict size bounds on all lower stages; regularity is not assumed. -/
def RankSmall {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (κ : M.Domain) : Prop :=
  ∀ {α W}, M.mem α κ → V_d I α W → ∃ γ, M.mem γ κ ∧ M.CardinalLessOrEqual I W γ

theorem inaccessible_small (hw : M.IsOmega ω) (above : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ) (strong : M.IsStrongLimitCardinal J μ) :
    RankSmall J μ :=
  fun {_ _} => ZFC.inaccessible_level_small_l J z hw above reg strong

theorem finite_bound (lim : M.IsLimitOrdinal μ) (rank : V_d J μ V)
    (v : Fin n → M.Domain) (hv : ∀ i, M.mem (v i) V) :
    ∃ p, M.mem p V ∧ ∀ i, M.mem (v i) p := by
  induction n with
  | zero =>
    obtain ⟨α,hα⟩ := lim.2.1
    exact ⟨α,ZF.v_ordinal_mem_l J Z rank hα,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p,pv,rest⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain ⟨q,qv,pair⟩ := rank_pairs Z rank lim (v 0) (v 0) (hv 0) (hv 0)
    obtain ⟨r,rv,pr,qr⟩ := v_joint_bound_l J rank pv qv
    exact ⟨r,rv,Fin.cases (qr _ ((pair _).mpr (.inl rfl))) (fun j => pr _ (rest j))⟩

theorem rank_sigma1 (hw : M.IsOmega ω)
    (card : M.IsCardinal J μ) (above : M.mem ω μ) (rank : V_d J μ V)
    (small : RankSmall J μ) (ne : Nonempty {x // M.mem x V})
    (φ : Formula 1 n) (closed : φ.FreeClosed) (sig : φ.IsSigma1)
    (ρ : Env (rt_model_l V ne) n)
    (big : Formula.satisfies (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) φ) :
    Formula.satisfies ρ φ := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw)
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive _ above)⟩
  obtain ⟨p,pv,all⟩ := finite_bound z lim rank (fun i => (ρ.bound i).val)
    (fun i => (ρ.bound i).property)
  obtain ⟨α,A,lt,a,pA⟩ := (ZF.v_limit_mem_l J Z rank lim.2.2 p).mp pv
  exact small_sigma1 z hw card above rank (v_transitive_l J a) (small lt a)
    ne φ closed sig ρ (fun i => (v_transitive_l J a).memberSubset pA _ (all i)) big

theorem rank_pi2 (hw : M.IsOmega ω)
    (card : M.IsCardinal J μ) (above : M.mem ω μ) (rank : V_d J μ V)
    (small : RankSmall J μ) (ne : Nonempty {x // M.mem x V})
    (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) (sig : φ.IsSigma1)
    (ρ : Env (rt_model_l V ne) n)
    (big : Formula.satisfies (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) (.forallE φ)) :
    Formula.satisfies ρ (.forallE φ) := by
  apply (Formula.satisfies_forall_iff _ _).mpr
  intro x
  apply rank_sigma1 z hw card above rank small ne φ closed sig (ρ.push x)
  exact Eq.mpr (congrArg (fun env => Formula.satisfies env φ)
    (image_env_push_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ x))
    ((Formula.satisfies_forall_iff _ _).mp big x.val)

/-- Upward absoluteness of the *failure* of a closed Π₂ assertion
with parameters from the rank segment, as used at the end of §2.1. -/
theorem rank_failure_up (hw : M.IsOmega ω)
    (card : M.IsCardinal J μ) (above : M.mem ω μ) (rank : V_d J μ V)
    (small : RankSmall J μ) (ne : Nonempty {x // M.mem x V})
    (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) (sig : φ.IsSigma1)
    (ρ : Env (rt_model_l V ne) n) (bad : ¬ Formula.satisfies ρ (.forallE φ)) :
    ¬ Formula.satisfies (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) (.forallE φ) :=
  fun h => bad (rank_pi2 z hw card above rank small ne φ closed sig ρ h)

end UltimateL.Prelim
