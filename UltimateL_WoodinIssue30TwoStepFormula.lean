import UltimateL_WoodinIssue30CheckedTruth
/-!
# Issue 30: compile the two-step point test

At the outer forcing choose a bound μ < δ, at the second forcing
allow size up to the checked δ itself. The intermediate real is chosen
in the first extension and checked into the second one; it is not
required to be old. The conclusion is a fixed formula, not an oracle
ranging over external generics.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


private def issue30RealRow (n : Nat) : Fin (n+1) → Term (n+3) :=
  Fin.cases .newest (fun i => .bound ⟨i.val+3,by omega⟩)
private def issue30SecondRow (n : Nat) : Fin (n+2) → Term (n+3) :=
  Fin.cases (.bound 1) (issue30RealRow n)

private noncomputable def issue30Error_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  let t := φ.code.erase.bind (issue30RealRow n)
  .existsE (.conj (fn0_m (.bound 2) (.bound 2) .newest)
    (.disj (.conj t ((issue30Small_m (.neg φ.code.erase)).bind (issue30SecondRow n)))
      (.conj (.neg t) ((issue30Small_m φ.code.erase).bind (issue30SecondRow n)))))

noncomputable def issue30Stable_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  .neg (Formula.existsMem .newest (issue30Small_m (issue30Error_m φ)))

private theorem issue30Error_closed {n : Nat} (φ : UnarySchema n) :
    (issue30Error_m φ).FreeClosed := by
  have row : ∀ i, (issue30RealRow n i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have row' : ∀ i, (issue30SecondRow n i).freeSupport = [] := Fin.cases rfl row
  have t := (Definitional.Formula.freeClosed_bind_iff_of_closed _ row _).mpr φ.code.closed
  exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨t,(Definitional.Formula.freeClosed_bind_iff_of_closed _ row' _).mpr
      (issue30Small_closed (φ:=.neg φ.code.erase) φ.code.closed)⟩,
    ⟨t,(Definitional.Formula.freeClosed_bind_iff_of_closed _ row' _).mpr
      (issue30Small_closed φ.code.closed)⟩⟩

theorem issue30Stable_closed {n : Nat} (φ : UnarySchema n) :
    (issue30Stable_m φ).FreeClosed := by
  exact ⟨⟨rfl,rfl⟩,issue30Small_closed (issue30Error_closed φ)⟩

private theorem issue30Error_sat_l (z : M.Models ZF) {n : Nat}
    (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) :
    Formula.satisfies ((a.push w).push δ) (issue30Error_m φ) ↔
      ∃ y, Fn0_d w w y ∧
        ((φ.denote a y ∧ Formula.satisfies ((a.push y).push δ)
          (issue30Small_m (.neg φ.code.erase))) ∨
        (¬ φ.denote a y ∧ Formula.satisfies ((a.push y).push δ)
          (issue30Small_m φ.code.erase))) := by
  simp only [issue30Error_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    fn0_sat_l z.1, Formula.satisfies_disj_iff, Formula.satisfies_neg_iff, Formula.satisfies_bind,
    UnarySchema.denote_iff]
  apply exists_congr
  intro y
  let r := ((a.push w).push δ).push y
  have h : Definitional.Env.substitute r (issue30RealRow n) = a.push y := by
    cases a
    exact congrArg (fun f => (⟨f,r.free⟩ : Env M _)) (funext (Fin.cases rfl (fun _ => rfl)))
  have h' : Definitional.Env.substitute r (issue30SecondRow n) = (a.push y).push δ := by
    cases a
    exact congrArg (fun f => (⟨f,r.free⟩ : Env M _)) (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  rw [show (Definitional.Env.substitute (((a.push w).push δ).push y) (issue30RealRow n)) = _ from h,
    show (Definitional.Env.substitute (((a.push w).push δ).push y) (issue30SecondRow n)) = _ from h']
  rfl

/- Exact equivalence for every externally countable ZFC structure,
including externally ill-founded ones. -/
set_option maxHeartbeats 1100000 in
theorem issue30Stable_sat_l {n : Nat} (φ : UnarySchema n)
    (a : Env M n) (w δ : M.Domain)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Formula.satisfies ((a.push w).push δ) (issue30Stable_m φ) ↔
      Issue30TwoStep C φ a w δ := by
  simp only [issue30Stable_m, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff]
  have outer μ := issue30Small_semantics Z (issue30Error_m φ) (issue30Error_closed φ)
    ((a.push w).push δ) μ count
  obtain ⟨u,onto⟩ := count
  constructor
  · intro none P V small O H g
    dsimp only
    intro k kg D U size L K l j jg y hy
    obtain ⟨μ,hd,le⟩ := small
    have Z' := preserves_zf_l O Z g
    have count' := extension_countable_l Z (B:=P) (R:=V) (z:=P) (G:=H) u onto
    apply Classical.byContradiction
    intro fail
    apply none
    refine ⟨μ,hd,(outer μ).mpr ⟨P,V,le,O,H,g,k,kg,?_⟩⟩
    rw [image_env_push_l, image_env_push_l, issue30Error_sat_l Z']
    refine ⟨y,hy,?_⟩
    by_cases ans : φ.denote (image_env_l (N:=extension_l M Z P V P H) k a) y
    · refine .inl ⟨ans,(issue30Small_semantics Z' (.neg φ.code.erase) φ.code.closed
        _ _ count').mpr ⟨D,U,size,L,K,l,j,jg,?_⟩⟩
      rw [image_env_push_l, Formula.satisfies_neg_iff]
      exact fun h => fail ⟨fun _ => (UnarySchema.denote_iff φ _ _).mpr h,fun _ => ans⟩
    · refine .inr ⟨ans,(issue30Small_semantics Z' φ.code.erase φ.code.closed
        _ _ count').mpr ⟨D,U,size,L,K,l,j,jg,?_⟩⟩
      rw [image_env_push_l]
      apply (UnarySchema.denote_iff φ _ _).mp
      apply Classical.byContradiction
      intro nans
      exact fail ⟨fun h => (ans h).elim,fun h => (nans h).elim⟩
  · rintro agree ⟨μ,hd,error⟩
    obtain ⟨P,V,le,O,H,g,k,kg,hit⟩ := (outer μ).mp error
    have Z' := preserves_zf_l O Z g
    have count' := extension_countable_l Z (B:=P) (R:=V) (z:=P) (G:=H) u onto
    have point := agree P V ⟨μ,hd,le⟩ O H g k kg
    rw [image_env_push_l, image_env_push_l, issue30Error_sat_l Z'] at hit
    obtain ⟨y,hy,fail⟩ := hit
    rcases fail with ⟨pos,neg⟩ | ⟨neg,pos⟩
    · obtain ⟨D,U,size,L,K,l,j,jg,no⟩ :=
        (issue30Small_semantics Z' (.neg φ.code.erase) φ.code.closed _ _ count').mp neg
      rw [image_env_push_l, Formula.satisfies_neg_iff] at no
      exact no ((UnarySchema.denote_iff φ _ _).mp ((point D U size L K l j jg y hy).mp pos))
    · obtain ⟨D,U,size,L,K,l,j,jg,yes⟩ :=
        (issue30Small_semantics Z' φ.code.erase φ.code.closed _ _ count').mp pos
      rw [image_env_push_l] at yes
      exact neg ((point D U size L K l j jg y hy).mpr ((UnarySchema.denote_iff φ _ _).mpr yes))

set_option maxHeartbeats 1100000 in
/-- The sound (not the converse) direction at any given pair of
filters uses the truth lemma but needs no choice of external generics,
and hence no countability of the model. -/
theorem issue30Stable_sound {n : Nat} (φ : UnarySchema n)
    (a : Env M n) (w δ : M.Domain)
    (satisfied : Formula.satisfies ((a.push w).push δ) (issue30Stable_m φ)) :
    Issue30TwoStep C φ a w δ := by
  have exhibit {N : Structure.{u}} (z : N.Models ZF) {m : Nat}
      (χ : Formula 1 m) (hc : χ.FreeClosed) (ρ : Env N m) (d : N.Domain)
      {P V : N.Domain} (le : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) P d)
      (O : Cond_order_d N P V P) {H : N.Domain → Prop} (g : Generic_d N P V P H)
      (k : N.Domain → (extension_l N z P V P H).Domain)
      (kg : ∀ t, Gval_d N P V P H t (k t))
      (yes : Formula.satisfies (image_env_l k ρ) χ) :
      Formula.satisfies (ρ.push d) (issue30Small_m χ) := by
    obtain ⟨q,_,force⟩ := (issue30_checked_at z O χ hc ρ g k kg).mpr yes
    exact (issue30Small_sat_l z χ hc ρ d).mpr ⟨P,V,le,O,q,force⟩
  simp only [issue30Stable_m, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff] at satisfied
  intro P V small O H g
  dsimp only
  intro k kg D U size L K l j jg y hy
  obtain ⟨μ,hd,le⟩ := small
  have Z' := preserves_zf_l O Z g
  apply Classical.byContradiction
  intro fail
  apply satisfied
  refine ⟨μ,hd,exhibit Z _ (issue30Error_closed φ) ((a.push w).push δ) μ le O g k kg ?_⟩
  rw [image_env_push_l, image_env_push_l, issue30Error_sat_l Z']
  refine ⟨y,hy,?_⟩
  by_cases ans : φ.denote (image_env_l (N:=extension_l M Z P V P H) k a) y
  · refine .inl ⟨ans,exhibit Z' (.neg φ.code.erase) φ.code.closed _ _ size L l j jg ?_⟩
    rw [image_env_push_l, Formula.satisfies_neg_iff]
    exact fun h => fail ⟨fun _ => (UnarySchema.denote_iff φ _ _).mpr h,fun _ => ans⟩
  · refine .inr ⟨ans,exhibit Z' φ.code.erase φ.code.closed _ _ size L l j jg ?_⟩
    rw [image_env_push_l]
    apply (UnarySchema.denote_iff φ _ _).mp
    apply Classical.byContradiction
    intro nans
    exact fail ⟨fun h => (ans h).elim,fun h => (nans h).elim⟩

#print axioms issue30Stable_sound

#print axioms issue30Stable_closed
#print axioms issue30Stable_sat_l
end UltimateL.Intro.WeakCollapse
