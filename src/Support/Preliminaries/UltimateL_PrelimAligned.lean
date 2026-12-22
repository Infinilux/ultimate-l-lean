import UltimateL_PrelimPreserve
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.Model.SetTheory.TransitiveImage

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal

universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {W : Structure.{w}}
    (c : M.Models ZFC) (d : N.Models ZFC) (wz : W.Models ZF)
    (i : M.Domain → W.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, W.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (j : N.Domain → W.Domain) (ji : Function.Injective j)
    (fj : ∀ a y, W.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
local notation "Z" => ZFC.models_zf_l c
local notation "Y" => ZFC.models_zf_l d
local notation "K" => ZF.modelsKP (ZFC.models_zf_l c)
local notation "L" => ZF.modelsKP (ZFC.models_zf_l d)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l d))
variable {ω μ α V U : M.Domain} {ω' μ' α' V' U' : N.Domain}

include ji fj in
theorem image_injection_iff {x y g : N.Domain} :
    N.IsSetInjectionFromTo J g x y ↔
    W.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP wz)) (j g) (j x) (j y) := by
  let ρ := (((⟨fun _ => x, fun _ => x⟩ : Env N 1).push y).push g)
  exact (co_inj0_iff_l L).symm.trans (((co_inj0_sat_l d.1 ρ (.bound 2) (.bound 1)
    .newest).symm.trans (delta0_image_l j ji fj
      (co_inj0_delta_l (.bound 2) (.bound 1) .newest) ρ)).trans
        ((co_inj0_sat_l wz.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest).trans
          (co_inj0_iff_l (ZF.modelsKP wz))))

include ii fi ji fj wz

/-- Rank membership below a common ordinal is absolute in the
two extensions even though neither is assumed included in the other. -/
theorem low_rank_iff (base : V_d I μ V) (base' : V_d J μ' V')
    (same : i μ = j μ') {x : M.Domain} {y : N.Domain} (eq : i x = j y) :
    M.mem x V ↔ N.mem y V' := by
  have ord := (KP.kp_ord_image_l K (ZF.modelsKP wz) i ii fi).mp (v_ordinal_l I base)
  obtain ⟨A,rank⟩ := ZF.v_exists_l _ wz ord
  have r := rk_image_mem_l Z wz i ii fi base rank x
  rw [eq] at r
  exact r.trans (rk_image_mem_l Y wz j ji fj base' (same ▸ rank) y).symm

/-- Push the smaller cut's size bounds along the equality of the two
larger ranks. The injection graph is a member of the common window;
one never needs the high side forcing to preserve the cut. -/
theorem aligned_small (top : V_d I α U) (top' : V_d J α' U')
    (lim : M.IsLimitOrdinal α) (matchTop : i α = j α') (aligned : i U = j U')
    (lt : M.mem μ α) (base : V_d I μ V) (base' : V_d J μ' V')
    (same : i μ = j μ') (small : CutSmall I μ V) :
    CutSmall J μ' V' := by
  have lt' : N.mem μ' α' := by
    apply (KP.kp_mem_image_l j ji fj).mp
    rw [← same, ← matchTop]
    exact (KP.kp_mem_image_l i ii fi).mpr lt
  have sub := (v_transitive_l J top').memberSubset (ZF.v_mem_l J Y base' top' lt')
  intro y yv
  have hh := (KP.kp_mem_image_l j ji fj).mpr (sub _ yv)
  rw [← aligned] at hh
  obtain ⟨x,_,eq⟩ := (fi U _).mp hh
  have xv := (low_rank_iff c d wz i ii fi j ji fj base base' same eq).mpr yv
  obtain ⟨γ,gm,g,hg⟩ := small xv
  have gv := ZF.v_ordinal_mem_l I Z base gm
  have gu : M.mem g U := by
    apply v_relation_mem_l I top lim (ZF.v_mem_l I Z base top lt)
    intro p hp
    obtain ⟨a,ha,b,hb,pair⟩ := (fn0_of_function_l K hg.1).1 p hp
    have tr := v_transitive_l I base
    exact ⟨a,tr _ xv _ ha,b,tr _ gv _ hb,pair⟩
  have gm' := (KP.kp_mem_image_l i ii fi).mpr gm
  have gu' := (KP.kp_mem_image_l i ii fi).mpr gu
  rw [same] at gm'
  rw [aligned] at gu'
  obtain ⟨γ',hγ',eg⟩ := (fj μ' _).mp gm'
  obtain ⟨g',_,ef⟩ := (fj U' _).mp gu'
  refine ⟨γ',hγ',g',(image_injection_iff d wz j ji fj).mpr ?_⟩
  rw [ef,eg,← eq]
  exact KP.kp_injection_image_l K (ZF.modelsKP wz) i ii fi hg

/-- Certificates of uncountability and size in the other extension,
derived from the aligned windows. There is no assumption that the
ordinal remains a cardinal in the ambient common universe. -/
theorem aligned_certificates (top : V_d I α U) (top' : V_d J α' U')
    (lim : M.IsLimitOrdinal α) (matchTop : i α = j α') (aligned : i U = j U')
    (lt : M.mem μ α) (base : V_d I μ V) (hw : M.IsOmega ω) (above : M.mem ω μ)
    (card : M.IsCardinal I μ) (small : RankSmall I μ) :
    ∃ ω' μ' V', i ω = j ω' ∧ i μ = j μ' ∧ N.IsOmega ω' ∧ N.mem ω' μ' ∧
      V_d J μ' V' ∧ N.IsCardinal J μ' ∧ RankSmall J μ' := by
  have below := (KP.kp_mem_image_l i ii fi).mpr lt
  rw [matchTop] at below
  obtain ⟨μ',_,eq⟩ := (fj α' _).mp below
  obtain ⟨ω',hw'⟩ := ZF.exists_omega Y
  obtain ⟨o,ho⟩ := ZF.exists_omega wz
  have wo := (KP.kp_omega_image_eq_l K (ZF.modelsKP wz) i ii fi hw ho).trans
    (KP.kp_omega_image_eq_l L (ZF.modelsKP wz) j ji fj hw' ho).symm
  have lt' := (KP.kp_mem_image_l i ii fi).mpr above
  rw [wo,← eq] at lt'
  have limμ := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card,ZF.exists_inclusionInjection Z I (card.1.transitive _ above)⟩
  have limμ' := (KP.kp_limit_image_l L (ZF.modelsKP wz) j ji fj).mpr
    (eq.symm ▸ (KP.kp_limit_image_l K (ZF.modelsKP wz) i ii fi).mp limμ)
  obtain ⟨V',base'⟩ := ZF.v_exists_l J Y limμ'.1
  have cut : CutSmall J μ' V' := aligned_small c d wz i ii fi j ji fj top top'
    lim matchTop aligned lt base base' eq.symm (small.cut c limμ base)
  exact ⟨ω',μ',V',wo,eq.symm,hw',(KP.kp_mem_image_l j ji fj).mp lt',base',
    cut.cardinal d base' limμ',cut.lower d base'⟩

omit ii fi ji fj wz in
/-- A witness to a bounded formula over finitely many low parameters
can be chosen below the cut. -/
theorem witness_low {n : Nat} (hw : N.IsOmega ω') (above : N.mem ω' μ')
    (base : V_d J μ' V') (card : N.IsCardinal J μ') (small : RankSmall J μ')
    (ψ : Formula 1 (n+1)) (closed : ψ.FreeClosed) (delta : ψ.IsDelta0)
    (ρ : Env N n) (low : ∀ t, N.mem (ρ.bound t) V')
    (hit : ∃ y, Formula.satisfies (ρ.push y) ψ) :
    ∃ y, N.mem y V' ∧ Formula.satisfies (ρ.push y) ψ := by
  have oV := ZF.v_ordinal_mem_l J Y base above
  let ne : Nonempty {x // N.mem x V'} := ⟨⟨ω',oV⟩⟩
  let τ : Env (rt_model_l V' ne) n :=
    ⟨fun t => ⟨ρ.bound t,low t⟩,fun _ => ⟨ω',oV⟩⟩
  have inner := rank_sigma1 d hw card above base small ne (.existsE ψ)
    closed (.existsE (.lift (.base delta))) τ
    ((Formula.closed_env_l (.existsE ψ) closed (ρ:=image_env_l (M:=rt_model_l V' ne) (N:=N) Subtype.val τ) (η:=ρ) rfl).mpr ((Formula.satisfies_exists_iff ρ ψ).mpr hit))
  obtain ⟨y,hy⟩ := (Formula.satisfies_exists_iff τ ψ).mp inner
  refine ⟨y.val,y.property,?_⟩
  have back := (rt_model_delta_l (v_transitive_l J base) ne delta (τ.push y)).mp hy
  exact (Formula.closed_env_l _ closed (funext (Fin.cases rfl
    (fun i => by simp only [image_env_l, Env.push, fin_cases_succ]; rfl)))).mp back

/-- End of the reflection argument with the actual data of (Υ).
The counterexample may be known only on the smaller rank segment.
Its two parameters have corresponding representatives in the other
extension, and the latter sees a failure at *every* possible witness,
not merely the witnesses of small rank. -/
theorem aligned_failure (top : V_d I α U) (top' : V_d J α' U')
    (lim : M.IsLimitOrdinal α) (matchTop : i α = j α') (aligned : i U = j U')
    (lt : M.mem μ α) (base : V_d I μ V) (hw : M.IsOmega ω) (above : M.mem ω μ)
    (card : M.IsCardinal I μ) (small : RankSmall I μ)
    (φ : Delta0BinarySchema 1) {a x : M.Domain} (ha : M.mem a V) (hx : M.mem x V)
    (bad : ∀ y, M.mem y V → ¬ Formula.satisfies
      (((⟨fun _ => a,fun _ => a⟩ : Env M 1).push x).push y) φ.code.erase) :
    ∃ b u : N.Domain, j b = i a ∧ j u = i x ∧
      ∀ y, ¬ Formula.satisfies
        (((⟨fun _ => b,fun _ => b⟩ : Env N 1).push u).push y) φ.code.erase := by
  obtain ⟨ω',μ',V',_,same,hw',above',base',card',small'⟩ :=
    aligned_certificates c d wz i ii fi j ji fj top top' lim matchTop aligned lt base hw
      above card small
  have sub := (v_transitive_l I top).memberSubset (ZF.v_mem_l I Z base top lt)
  have map {z} (h : M.mem z V) : ∃ y, j y = i z ∧ N.mem y V' := by
    have h' := (KP.kp_mem_image_l i ii fi).mpr (sub _ h)
    rw [aligned] at h'
    obtain ⟨y,_,eq⟩ := (fj U' _).mp h'
    exact ⟨y,eq,(low_rank_iff c d wz i ii fi j ji fj base base' same eq.symm).mp h⟩
  obtain ⟨b,ba,bv⟩ := map ha
  obtain ⟨u,ux,uv⟩ := map hx
  refine ⟨b,u,ba,ux,?_⟩
  intro y hy
  let ρ := (⟨fun _ => b,fun _ => b⟩ : Env N 1).push u
  have low : ∀ t, N.mem (ρ.bound t) V' := Fin.cases uv (fun _ => bv)
  obtain ⟨v,vv,hv⟩ := witness_low d hw' above' base' card' small' φ.code.erase
    φ.code.closed φ.delta0 ρ low ⟨y,hy⟩
  have l' : N.mem μ' α' := by
    apply (KP.kp_mem_image_l j ji fj).mp
    rw [← same, ← matchTop]
    exact (KP.kp_mem_image_l i ii fi).mpr lt
  have vU := (v_transitive_l J top').memberSubset (ZF.v_mem_l J Y base' top' l') _ vv
  have src := (KP.kp_mem_image_l j ji fj).mpr vU
  rw [← aligned] at src
  obtain ⟨s,_,sv⟩ := (fi U _).mp src
  have sv' := (low_rank_iff c d wz i ii fi j ji fj base base' same sv).mpr vv
  apply bad s sv'
  let η := (⟨fun _ => a,fun _ => a⟩ : Env M 1).push x
  apply (delta0_image_l i ii fi φ.delta0 (η.push s)).mpr
  have ext := (delta0_image_l j ji fj φ.delta0 (ρ.push v)).mp hv
  rw [image_env_push_l] at ext ⊢
  rw [sv]
  have eq : image_env_l j ρ = image_env_l i η := by
    unfold ρ η
    rw [image_env_push_l,image_env_push_l,ux]
    simp only [image_env_l,ba]
  rw [eq] at ext
  exact ext

end UltimateL.Prelim
