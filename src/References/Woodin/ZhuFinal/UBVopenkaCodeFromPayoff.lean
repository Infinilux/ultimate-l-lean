import UBVopenkaCanonicalIndexed
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- The original fixed relative formula defines A from S alone; no
extra OD[S] hypothesis is needed for an actual ∞-Borel code. -/
theorem vp_payoff_od {A w R : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    Ob_d S A := by
  let ρ : Env M 2 := ⟨fun i=>[S,w].get i,fun _=>S⟩
  let ix : Fin 2 → Fin 4 := Fin.cases 2 (fun _ => 0)
  let ψ : UnarySchema 2 := ⟨closedₛ[by
      refine ⟨⟨rfl,rfl⟩,?_,?_⟩
      · simp -implicitDefEqProofs
      · exact (Definitional.Formula.freeClosed_rename ix (vpPay_m φ)).mpr (vpPay_closed φ closed)]
    .forallE (.iff (.mem .newest (.bound 1))
      (.conj (fn0_m (.bound 3) (.bound 3) .newest) ((vpPay_m φ).rename ix)))⟩
  have read X : ψ.denote ρ X ↔ ∀ y, M.mem y X ↔ M.mem y R ∧
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ) := by
    simp only [ψ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1,
      Formula.satisfies_rename]
    apply forall_congr'
    intro y
    exact iff_congr Iff.rfl (and_congr ⟨fun h => (real.2 y).mpr (fn0_function_l K h),fun h => fn0_of_function_l K ((real.2 y).mp h)⟩
      (Formula.closed_env_l (vpPay_m φ) (vpPay_closed φ closed)
        (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
  -- Use explicit equality of environments rather than external truth.
  have actual y : M.mem y A ↔ M.mem y R ∧
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ) :=
    ⟨fun h => ⟨sub y h,(pay y (sub y h)).mp h⟩,fun h => (pay y h.1).mpr h.2⟩
  apply ob_closed_l Z S ψ ρ (Fin.cases (ob_parameter_l Z S)
    (Fin.cases (ob_ordinal_l Z S (real.1.isOrdinal K)) (fun i=>i.elim0)))
  intro X
  exact (read X).trans ⟨fun h => Z.1.eq_of_same_members X A fun y =>
    (h y).trans (actual y).symm,fun eq => eq.symm ▸ actual⟩

/-- The actual real space and every one of its subsets lie below the
strong-limit cardinal κ>ω. No relative CH is needed. -/
theorem vp_payoff_small {A w R κ : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset A R) (strong : M.IsStrongLimitCardinal J κ) (wk : M.mem w κ) :
    ∃ μ,M.mem μ κ ∧ M.CardinalLessOrEqual J A μ := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K w w
  obtain ⟨f,ff⟩ := ZF.exists_identityBijection Z J w
  have inf : M.IsInfiniteCardinal J w w := ⟨ZF.omega_cardinal_l J Z real.1,⟨f,ff.1⟩⟩
  have psize := ZF.infinite_product_l J Z real.1 inf ⟨f,ff.1⟩ ⟨f,ff.1⟩ prod
  obtain ⟨Q,power⟩ := ZF.exists_powerSet Z P
  obtain ⟨μ,mk,qs⟩ := ZF.strong_power_bound_l J Z strong wk psize power
  have aQ : M.MemberSubset A Q := by
    intro x xa
    apply (power x).mpr
    intro p px
    obtain ⟨n,m,pair⟩ := ((real.2 x).mp (sub x xa)).1.1 p px
    have nm : Rd_entry_d n m x := ⟨p,pair,px⟩
    have fn := (real.2 x).mp (sub x xa)
    exact (prod p).mpr ⟨n,fn.input_mem_of_pairMember nm,m,fn.output_mem_of_pairMember nm,pair⟩
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J aQ
  obtain ⟨j,jj⟩ := qs
  exact ⟨μ,mk,ZF.exists_compositionInjection Z J ii jj⟩

theorem vp_canonical_code_of_payoff {A w R κ : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset A R) (non : ∃ y,M.mem y A)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (strong : M.IsStrongLimitCardinal J κ) (wk : M.mem w κ) :
    ∃ a b l z E U,VpCanonicalCode Z S A w a b l z E U ∧
      M.mem a κ ∧ M.mem b κ ∧ (∀ y,M.mem y A ↔ VpIndexOutput a b l z E U y) := by
  obtain ⟨μ,mk,sz⟩ := vp_payoff_small Z real sub strong wk
  exact vp_canonical_code_bounded Z S real sub (vp_payoff_od Z S real sub φ closed pay)
    non ss φ closed pay strong mk sz

#print axioms vp_payoff_od
#print axioms vp_payoff_small
#print axioms vp_canonical_code_of_payoff
end UltimateL.HODSeat.RelativeDegree.Vopenka
