import UltimateL_PrelimSigmaOne

/-! # Choosing and transporting the lower cut for §2.1

One finite Lévy reflection instance reflects *all* requested formulas
at once, including an extra well-orderability clause which ensures the
cardinal bounds needed for the final Π₂ step. No regularity of the
lower cut or reflection for a proper class of formulas is assumed.
-/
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

/-- Each set in the rank segment has an ordinal representative there.
Kept as one fixed, pure membership formula so this can be moved again. -/
noncomputable def repCode : Formula 1 1 :=
  .existsE (.conj (Formula.isOrdinal .newest)
    (.existsE (Formula.isBijectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2))))

theorem repCode_closed : repCode.FreeClosed := 
  ⟨Formula.isOrdinal_freeClosed _ rfl,
    Formula.isBijectionFromTo_freeClosed kpair_convention_l _ _ _ rfl rfl rfl⟩

def CutSmall {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (μ V : M.Domain) : Prop :=
  ∀ {x}, M.mem x V → ∃ γ, M.mem γ μ ∧ M.CardinalLessOrEqual I x γ

/-- A direct formulation of the finite reflection conclusion on the
actual restricted membership structure. -/
def Reflects (M : Structure) (V : M.Domain) (ψ : Formula 1 n) : Prop :=
  ∀ ne (ρ : Env (rt_model_l (M:=M) V ne) n),
    Formula.satisfies (image_env_l (M:=rt_model_l V ne) (N:=M) Subtype.val ρ) ψ ↔
    Formula.satisfies ρ ψ

include z in
theorem transfer_reflection (rank : V_d J μ V) (ψ : Formula 1 n)
    (closed : ψ.FreeClosed) (refl : Lr_reflect_d ψ V) : Reflects M V ψ := by
  intro ne ρ
  obtain ⟨x⟩ := ne
  obtain ⟨c,R,model,mem⟩ := smdl_membership_l J Z ⟨x.val,x.property⟩
  let τ : Env (smdl_structure_l J (R:=R) model.2.1) n := ⟨ρ.bound,ρ.free⟩
  exact (lr_model_l J model mem (v_transitive_l J rank) ψ closed refl
    (image_env_l (M:=rt_model_l V _) (N:=M) Subtype.val ρ) τ (fun _ => rfl)).trans
      (smem_formula_l J ⟨model,mem⟩ ⟨x⟩ ψ ρ).symm

include z in
theorem rep_true (ρ : Env M 1) : Formula.satisfies ρ repCode := by
  obtain ⟨γ,card,f,bij⟩ := ZFC.cardinal_rep_l J z (ρ.bound 0)
  apply (Formula.satisfies_exists_iff _ _).mpr
  refine ⟨γ,(Formula.satisfies_conj_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · exact (Formula.satisfies_isOrdinal_iff _ _).mpr card.1
  · apply (Formula.satisfies_exists_iff _ _).mpr
    exact ⟨f,(Formula.satisfies_isBijectionFromTo_iff J z.1 ((ρ.push γ).push f)
      .newest (.bound 1) (.bound 2)).mpr bij⟩

theorem cut_small_of_rep (rank : V_d J μ V) (all :
    ∀ ne (ρ : Env (rt_model_l (M:=M) V ne) 1), Formula.satisfies ρ repCode) :
    CutSmall J μ V := by
  intro x hx
  let ne : Nonempty {a // M.mem a V} := ⟨⟨x,hx⟩⟩
  let ρ : Env (rt_model_l V ne) 1 := ⟨fun _ => ⟨x,hx⟩,fun _ => ⟨x,hx⟩⟩
  obtain ⟨γ,g⟩ := (Formula.satisfies_exists_iff _ _).mp (all ne ρ)
  obtain ⟨ord,ex⟩ := (Formula.satisfies_conj_iff _ _ _).mp g
  have tr := v_transitive_l J rank
  have o := (rt_ordinal_iff_l tr ne K γ).mp ((Formula.satisfies_isOrdinal_iff _ _).mp ord)
  obtain ⟨f,hf⟩ := (Formula.satisfies_exists_iff _ _).mp ex
  have bij : M.IsSetBijectionFromTo J f.val γ.val x :=
    (rt_bijection_formula_l tr ne z.1 (KP.exists_pair K) ((ρ.push γ).push f)
      .newest (.bound 1) (.bound 2)).mp hf
  obtain ⟨i,hi⟩ := ZF.exists_inverseBijection Z J bij
  exact ⟨γ.val,ZF.v_ordinal_height_l Z rank o γ.property,i,hi.1⟩

theorem CutSmall.lower (rank : V_d J μ V) (small : CutSmall J μ V) : RankSmall J μ :=
  fun {_ _} lt a => small (ZF.v_mem_l J Z a rank lt)

/-- Cantor's theorem shows that a bound for the sets at all ranks
below a limit cut already makes that cut a cardinal. -/
theorem CutSmall.cardinal (rank : V_d J μ V) (lim : M.IsLimitOrdinal μ)
    (small : CutSmall J μ V) : M.IsCardinal J μ := by
  refine ⟨lim.1,?_⟩
  rintro β lt ⟨j,hj⟩
  obtain ⟨P,pow,cantor⟩ := ZF.exists_powerSet_cardinalLess Z J β
  obtain ⟨γ,hγ,f,hf⟩ := small (v_power_mem_l J rank lim
    (ZF.v_ordinal_mem_l J Z rank lt) pow)
  obtain ⟨g,hg⟩ := ZF.exists_inverseBijection Z J hj
  have sub := lim.1.transitive _ hγ
  exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cantor.1
    (ZF.exists_compositionInjection Z J ⟨hf.1.mono_target_l J sub,hf.2⟩ hg.1))

theorem CutSmall.strong (rank : V_d J μ V) (lim : M.IsLimitOrdinal μ)
    (small : CutSmall J μ V) : M.IsStrongLimitCardinal J μ := by
  have card := small.cardinal z rank lim
  refine ⟨card,?_⟩
  intro β lt P pow
  obtain ⟨γ,hγ,f,hf⟩ := small (v_power_mem_l J rank lim
    (ZF.v_ordinal_mem_l J Z rank lt) pow)
  have sub := lim.1.transitive _ hγ
  refine ⟨⟨f,hf.1.mono_target_l J sub,hf.2⟩,?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,hj⟩ := ZF.exists_inverseBijection Z J hi
  exact card.2 γ hγ (ZF.equinumerous_of_cardinalLessOrEqual Z J
    (ZF.exists_inclusionInjection Z J sub) (ZF.exists_compositionInjection Z J hj.1 hf))

theorem reflect_cut (Φ : List Lr_formula) (A : M.Domain) :
    ∃ μ V, V_d J μ V ∧ M.IsLimitOrdinal μ ∧ M.mem A V ∧ CutSmall J μ V ∧
      M.IsStrongLimitCardinal J μ ∧ ∀ q ∈ Φ, Reflects M V q.2.1 := by
  let q : Lr_formula := ⟨1,repCode,repCode_closed⟩
  obtain ⟨μ,V,rank,lim,inside,all⟩ := ZF.lr_finite_l J Z (q :: Φ) A
  have h := transfer_reflection z rank repCode repCode_closed (all q (.head _))
  have small : CutSmall J μ V := cut_small_of_rep z rank (fun ne ρ => (h ne ρ).mp (rep_true z _))
  exact ⟨μ,V,rank,lim,inside,small,small.strong z rank lim,
    fun p hp => transfer_reflection z rank p.2.1 p.2.2 (all p (.tail _ hp))⟩

/-- The lower rank can be chosen above *any* additional ground set
(e.g. a pair of names) while reflecting a finite list of formulas and
retaining the actual algebras and end-extension posets. The upper rank
is taken inaccessible in this proper-class Woodin specialization. -/
theorem reflected_forcings
    {δ p P R : M.Domain} {k : Kind}
    (woods : M.SatisfiesSentence Axioms.woodin_proper)
    (sc : Intro.SupercompactAt J δ) (tower : Tower J k ω δ X P R)
    (cond : M.mem p P) (κ f A : M.Domain) (Φ : List Lr_formula) :
    ∃ μ V, V_d J μ V ∧ M.mem δ μ ∧ M.mem A V ∧ M.mem κ V ∧ M.mem f V ∧
      CutSmall J μ V ∧ M.IsStrongLimitCardinal J μ ∧
      (∀ q ∈ Φ, Reflects M V q.2.1) ∧
      ∃ θ a, Parameters.ForInput a k ω κ δ μ θ X P R p f ∧
        M.IsStrongLimitCardinal J a.theta ∧
        (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
        ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨t,ht⟩ := KP.exists_pair K κ f
  obtain ⟨s,hs⟩ := KP.exists_pair K δ A
  obtain ⟨b,hb⟩ := KP.exists_pair K t s
  obtain ⟨μ,V,base,_,bv,small,strong,refl⟩ := reflect_cut z Φ b
  have tr := v_transitive_l J base
  have tv := tr _ bv _ ((hb t).mpr (.inl rfl))
  have sv := tr _ bv _ ((hb s).mpr (.inr rfl))
  have dm := ZF.v_ordinal_height_l Z base tower.limit.1 (tr _ sv _ ((hs δ).mpr (.inl rfl)))
  have ki := tr _ tv _ ((ht κ).mpr (.inl rfl))
  have fi := tr _ tv _ ((ht f).mpr (.inr rfl))
  exact ⟨μ,V,base,dm,tr _ sv _ ((hs A).mpr (.inr rfl)),ki,fi,small,strong,refl,
    realize_for_woodins z woods sc tower cond dm base ki fi⟩

end UltimateL.Prelim
