import UBVopenkaGenericRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

theorem full_surj_truth {N D : Structure.{0}} (e : FullMap N D) (onto : Function.Surjective e.map)
    {n : Nat} (φ : Formula 1 n) (ρ : Env N n) :
    Formula.satisfies (image_env_l e.map ρ) φ ↔ Formula.satisfies ρ φ := by
  induction φ with
  | truth | falsum => rfl
  | mem s t => exact (delta0_image_l e.map e.inj e.full (.mem s t) ρ).symm
  | atom r h ts => exact (delta0_image_l e.map e.inj e.full (.atom r h ts) ρ).symm
  | neg φ ih => exact not_congr (ih ρ)
  | conj φ ψ ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj φ ψ ih jh => exact or_congr (ih ρ) (jh ρ)
  | imp φ ψ ih jh => exact imp_congr (ih ρ) (jh ρ)
  | iff φ ψ ih jh => exact iff_congr (ih ρ) (jh ρ)
  | existsE φ ih =>
    change (∃ y, Formula.satisfies ((image_env_l e.map ρ).push y) φ) ↔
      ∃ x,Formula.satisfies (ρ.push x) φ
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := onto y
      rw [← image_env_push_l] at hy
      exact ⟨x,(ih (ρ.push x)).mp hy⟩
    · rintro ⟨x,hx⟩
      refine ⟨e.map x,?_⟩
      rw [← image_env_push_l]
      exact (ih (ρ.push x)).mpr hx
  | forallE φ ih =>
    change (∀ y, Formula.satisfies ((image_env_l e.map ρ).push y) φ) ↔
      ∀ x,Formula.satisfies (ρ.push x) φ
    constructor
    · intro h x
      apply (ih (ρ.push x)).mp
      rw [image_env_push_l]
      exact h (e.map x)
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      rw [← image_env_push_l]
      exact (ih (ρ.push x)).mpr (h x)

/-- The literal L(S,x) truth is invariant under any member-full
embedding with the same actual ordinals and matching seed parameters.
This is not elementarity of the ambient universes. -/
theorem relative_payoff_image {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (allOrd : ∀ α,M.IsOrdinal α → ∃ a,N.IsOrdinal a ∧ e.map a=α)
    {s x T : N.Domain} {U : M.Domain}
    (seed : Seed (M:=N) s x T) (target : Seed (M:=M) (e.map s) (e.map x) U)
    (φ : Formula 1 2) (closed : φ.FreeClosed) :
    let η : Env (relativeModel W T) 2 := ⟨fun i => Fin.cases
      ⟨s,seed.contains_left W⟩ (fun _ => ⟨x,seed.contains_right W⟩) i,fun _ => ⟨s,seed.contains_left W⟩⟩
    let ρ : Env (relativeModel Z U) 2 := ⟨fun i => Fin.cases
      ⟨e.map s,target.contains_left Z⟩ (fun _ => ⟨e.map x,target.contains_right Z⟩) i,
      fun _ => ⟨e.map s,target.contains_left Z⟩⟩
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ := by
  intro η ρ
  let M0 := relativeModel W T
  let M1 := relativeModel Z U
  let ii : Im_d (M:=M) (N:=N) e.map := ⟨e.inj,e.full,fun a oa => (allOrd a oa).imp fun w hw => hw.2⟩
  have seedEq : e.map T=U := (seed.image Z W ii).unique Z target
  let k := ZF.models_kpi_l W
  let l := ZF.models_kpi_l Z
  have forward {a : N.Domain} (p : La_d T a) : La_d U (e.map a) := by
    obtain ⟨b,hb,eq⟩ := relative_member k l l e (FullMap.identity M)
      (fun α hα => ⟨e.map α,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp hα,rfl⟩)
      seedEq p
    exact eq.symm ▸ hb
  have backward {a : M.Domain} (p : La_d U a) : ∃ b : N.Domain,La_d T b ∧ e.map b=a := by
    obtain ⟨b,hb,eq⟩ := relative_member l k l (FullMap.identity M) e
      (fun α hα => (allOrd α hα).imp fun b hb => ⟨hb.1,hb.2.symm⟩) seedEq.symm p
    exact ⟨b,hb,eq.symm⟩
  let f : M0.Domain → M1.Domain := fun a => ⟨e.map a.val,forward a.property⟩
  have fi : Function.Injective f := fun a b eq => Subtype.ext (e.inj (congrArg (fun a : M1.Domain => a.val) eq))
  have ff : ∀ a y,M1.mem y (f a) ↔ ∃ x,M0.mem x a ∧ f x=y := by
    intro a y
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := (e.full a.val y.val).mp h
      have alive := la_transitive_l T k seed.transitive a.property hb
      exact ⟨⟨b,alive⟩,hb,Subtype.ext eq⟩
    · rintro ⟨b,hb,rfl⟩
      exact e.mem.mpr hb
  have fo : Function.Surjective f := fun a =>
    (backward a.property).elim fun b hb => ⟨⟨b,hb.1⟩,Subtype.ext hb.2⟩
  have read := full_surj_truth ⟨f,fi,ff⟩ fo φ η
  exact ((Formula.closed_env_l φ closed (ρ := image_env_l f η) (η := ρ)
    (funext (Fin.cases (Subtype.ext rfl) (fun _ => Subtype.ext rfl)))).symm.trans read).symm

/-- The actual ∞-Borel predicate: use the smallest transitive seed of
{S,x} and evaluate the original fixed formula in its full L-class. -/
noncomputable def vpPay_m (φ : Formula 1 2) : Formula 1 2 :=
  .existsE (.existsE (.conj (Formula.isUnorderedPair (.bound 1) (.bound 2) (.bound 3))
    (.conj (tc_m (.bound 1) .newest)
      (la_rel_m φ .newest (fun i => [.bound 2,.bound 3].get i)))))

theorem vpPay_closed (φ : Formula 1 2) (closed : φ.FreeClosed) : (vpPay_m φ).FreeClosed := by
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl rfl rfl,tc_m_freeClosed _ _ rfl rfl,
    la_rel_closed_l φ closed _ _ rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))⟩

theorem vpPay_read {N : Structure.{0}} (W : N.Models ZF) (φ : Formula 1 2) (closed : φ.FreeClosed)
    (ρ : Env N 2) {T : N.Domain} (seed : Seed (M:=N) (ρ.bound 0) (ρ.bound 1) T) :
    Formula.satisfies ρ (vpPay_m φ) ↔
      Formula.satisfies (⟨fun i => Fin.cases
        ⟨ρ.bound 0,seed.contains_left W⟩ (fun _ => ⟨ρ.bound 1,seed.contains_right W⟩) i,
        fun _ => ⟨ρ.bound 0,seed.contains_left W⟩⟩ : Env (relativeModel W T) 2) φ := by
  let η : Env (relativeModel W T) 2 := ⟨fun i => Fin.cases
    ⟨ρ.bound 0,seed.contains_left W⟩ (fun _ => ⟨ρ.bound 1,seed.contains_right W⟩) i,
    fun _ => ⟨ρ.bound 0,seed.contains_left W⟩⟩
  constructor
  · intro h
    simp only [vpPay_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l N W.1,tc_sat_l] at h
    obtain ⟨p,T',pair,tc,sat⟩ := h
    have eq := (show Seed (M:=N) (ρ.bound 0) (ρ.bound 1) T' from ⟨p,pair,tc⟩).unique W seed
    subst T'
    exact (la_rel_sat_l (ZF.models_kpi_l W) T seed.transitive φ closed η
      ((ρ.push p).push T) .newest (fun i => [.bound 2,.bound 3].get i)
      rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).mp sat
  · intro h
    obtain ⟨p,pair,tc⟩ := seed
    have tr : N.TransitiveSet T := tc.1
    have sat := (la_rel_sat_l (ZF.models_kpi_l W) T tr φ closed η
      ((ρ.push p).push T) .newest (fun i => [.bound 2,.bound 3].get i)
      rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).mpr h
    simp only [vpPay_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair_sat_l N W.1,tc_sat_l]
    exact ⟨p,T,pair,tc,sat⟩

theorem vpPay_image (Z : M.Models ZF) {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (allOrd : ∀ α,M.IsOrdinal α → ∃ a,N.IsOrdinal a ∧ e.map a=α)
    (φ : Formula 1 2) (closed : φ.FreeClosed) (ρ : Env N 2) :
    Formula.satisfies ρ (vpPay_m φ) ↔ Formula.satisfies (image_env_l e.map ρ) (vpPay_m φ) := by
  obtain ⟨T,seed⟩ := seed_exists W (ρ.bound 0) (ρ.bound 1)
  obtain ⟨U,target⟩ := seed_exists Z (e.map (ρ.bound 0)) (e.map (ρ.bound 1))
  exact (vpPay_read W φ closed ρ seed).trans
    ((relative_payoff_image Z W e allOrd seed target φ closed).trans
      (vpPay_read Z φ closed (image_env_l e.map ρ) target).symm)

#print axioms vpPay_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
