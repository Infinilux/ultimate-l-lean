import UltimateL_WoodinGHOracleListDecoder
import UltimateL_WoodinGHThinCount

/-! If a successful second-order test has an internally countable
oracle, let HC quantify over the oracle itself. No common countable
family is required. The final projective code only uses the full-real
predicate, independent of the oracle and of the input real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def ghOracleHC : {n m : Nat} → Rt_form_m n → (Fin n → Fin m) → Fin m → Kh_form_m m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, a, _ => .equal (a i) (a j)
  | _, _, .member i j, a, _ => .member (a i) (a j)
  | _, _, .holds i, a, d => .member (a i) d
  | _, _, .bounded ψ cl _, a, _ => kh_rename_m (Kh_form_m.of_formula_l ψ cl) a
  | _, _, .conj p q, a, d => .conj (ghOracleHC p a d) (ghOracleHC q a d)
  | _, _, .neg p, a, d => .neg (ghOracleHC p a d)
  | _, _, .existsR p, a, d => .existsE (.conj (.holds 0)
      (ghOracleHC p (Fin.cases 0 (Fin.succ ∘ a)) d.succ))
  | _, _, .forallR p, a, d => .neg (.existsE (.conj (.holds 0)
      (.neg (ghOracleHC p (Fin.cases 0 (Fin.succ ∘ a)) d.succ))))

include Z in
private theorem gh_oracle_hc_read {R : M.Domain} {H : M.Domain → Prop}
    (trans : ∀ x, H x → ∀ y, M.mem y x → H y) (all : ∀ r, M.mem r R → H r)
    {n m} (p : Rt_form_m n) (a : Fin n → Fin m) (d : Fin m)
    (v : Fin m → M.Domain) (own : ∀ i, H (v i)) :
    Kh_truth_d R H (ghOracleHC p a d) v ↔ Rt_truth_d (v d) R p (v ∘ a) := by
  induction p generalizing m with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds _ => rfl
  | bounded ψ cl delta =>
    exact (kh_rename_truth_l _ a v).trans
      (kh_delta0_truth_l Z.1 R trans ψ cl delta _ (fun i => own (a i)) (own d))
  | neg _ ih => exact not_congr (ih a d v own)
  | conj _ _ ih jh => exact and_congr (ih a d v own) (jh a d v own)
  | existsR p ih =>
    have step y (yr : M.mem y R) := ih (Fin.cases 0 (Fin.succ ∘ a)) d.succ
      (Fin.cases y v) (Fin.cases (all y yr) own)
    have eq y : (Fin.cases y v) ∘ (Fin.cases 0 (Fin.succ ∘ a)) = Fin.cases y (v ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨y,_,yr,h⟩
      exact ⟨y,yr,eq y ▸ (step y yr).mp h⟩
    · rintro ⟨y,yr,h⟩
      exact ⟨y,all y yr,yr,(step y yr).mpr (eq y ▸ h)⟩
  | forallR p ih =>
    have step y (yr : M.mem y R) := ih (Fin.cases 0 (Fin.succ ∘ a)) d.succ
      (Fin.cases y v) (Fin.cases (all y yr) own)
    have eq y : (Fin.cases y v) ∘ (Fin.cases 0 (Fin.succ ∘ a)) = Fin.cases y (v ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · intro yes y yr
      exact eq y ▸ (step y yr).mp (Classical.byContradiction
        (fun bad => yes ⟨y,all y yr,yr,bad⟩))
    · rintro yes ⟨y,_,yr,no⟩
      exact no ((step y yr).mpr (eq y ▸ yes y yr))

private noncomputable def ghCountedOracleTest (φ : Rt_form_m 4) : Kh_form_m 5 :=
  .existsE (.conj (.neg (.existsE (.conj (.member 0 1) (.neg (.holds 0)))))
    (ghOracleHC φ (fun j => [1,2,4,5].get j) 0))

variable {w R θ x f g r : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w)

include real idx dc in
set_option maxHeartbeats 1600000 in
theorem gh_counted_oracle_projective (φ : Rt_form_m 4) (xr : M.mem x R) (rr : M.mem r R) :
    Rt_truth_d R R (ghFourReal (ghCountedOracleTest φ)) (fun j => [r,x,f,g].get j) ↔
      ∃ D, M.MemberSubset D R ∧ M.CardinalLessOrEqual J D w ∧
        Rt_truth_d D R φ (fun j => [r,x,f,g].get j) := by
  refine (gh_four_real_truth_dc Z real dc idx (fun _ => id) rr xr _).trans ?_
  obtain ⟨wh,re⟩ := gh_counted_omega_reals Z real.1
  let v : Fin 5 → M.Domain := fun j => [r,x,w,f,g].get j
  have all a (ar : M.mem a R) := re a (fn0_of_function_l K ((real.2 a).mp ar))
  have own : ∀ j, Kh_counted_d w (v j) :=
    Fin.cases (all r rr) (Fin.cases (all x xr) (Fin.cases wh (Fin.cases (re f idx.fst)
      (Fin.cases (re g idx.snd) (fun i => i.elim0)))))
  let a (j : Fin 4) : Fin 6 := [1,2,4,5].get j
  have test D (dh : Kh_counted_d w D) :
      Kh_truth_d R (Kh_counted_d w) (ghOracleHC φ a 0) (Fin.cases D v) ↔
        Rt_truth_d D R φ (fun j => [r,x,f,g].get j) := by
    have eq : Fin.cases D v ∘ a = fun j => [r,x,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
    have hread : Kh_truth_d R (Kh_counted_d w) (ghOracleHC φ a 0) (Fin.cases D v) ↔
        Rt_truth_d D R φ (Fin.cases D v ∘ a) :=
      gh_oracle_hc_read Z gh_hc_trans all φ a 0 (Fin.cases D v) (Fin.cases dh own)
    rw [eq] at hread
    exact hread
  constructor
  · rintro ⟨D,dh,good,yes⟩
    refine ⟨D,?_,gh_thin_small Z real.1 dh,(test D dh).mp yes⟩
    intro u ud
    exact Classical.byContradiction (fun no => good ⟨u,gh_hc_trans D dh u ud,ud,no⟩)
  · rintro ⟨D,dr,sz,yes⟩
    have dh := gh_thin_count Z real dr sz
    exact ⟨D,dh,fun ⟨u,_,ud,no⟩ => no (dr u ud),(test D dh).mpr yes⟩

variable (ad : AD_d J) (th : Theta J R θ)
include real ad dc th in
private theorem gh_oracle_list_of_full_template {h : M.Domain → Prop} (φ : Rt_form_m 4)
    (law : ∀ r, M.mem r R → (h r ↔ Rt_truth_d R R φ (fun j => [r,x,f,g].get j))) :
    GhOracleListReads Z w R θ x f g h := by
  have pres : GhPresented Z w R θ R := gh_presented_of_pc Z real (fun _ => id)
    (gh_pc_congr Z (gh_pc_unconditional_top Z real ad dc th)
      (fun y yf => ⟨fun _ => (real.2 y).mpr (fn0_function_l K yf),fun _ => trivial⟩))
  obtainₛ C,sing := ⟪{R}⟫
  obtainₛ (point) F,fn,entries := ⟪i ∈ w ↦ D ∈ C | GhEqual(D,R)⟫ using J
  case value =>
    exact fun _ _ => ⟨R,(sing R).mpr rfl,rfl,fun _ e => e.symm⟩
  obtain ⟨o,_,ow⟩ := real.1.1.1
  refine ⟨φ,C,F,fn,fun i D hD => ?_,?_⟩
  · obtain rfl := ((entries i D).mp hD).2
    exact pres
  intro y yr
  have read := law y yr
  refine read.trans ⟨fun pass => ⟨o,ow,R,(entries o R).mpr ⟨ow,rfl⟩,pass⟩,?_⟩
  rintro ⟨i,_,D,hD,pass⟩
  obtain rfl := ((entries i D).mp hD).2
  exact pass

include real idx dc ad th in
theorem gh_oracle_list_of_counted_search {h : M.Domain → Prop} (φ : Rt_form_m 4)
    (xr : M.mem x R) (law : ∀ r, M.mem r R → (h r ↔
      ∃ D, M.MemberSubset D R ∧ M.CardinalLessOrEqual J D w ∧
        Rt_truth_d D R φ (fun j => [r,x,f,g].get j))) :
    GhOracleListReads Z w R θ x f g h := by
  exact gh_oracle_list_of_full_template Z real dc ad th _ fun y yr =>
    (law y yr).trans (gh_counted_oracle_projective Z real idx dc φ xr yr).symm

private noncomputable def ghRealBoundedHit (ψ : Formula 1 3) (cl : ψ.FreeClosed) : Kh_form_m 5 :=
  .existsE (kh_rename_m (Kh_form_m.of_formula_l ψ cl) (fun j => [0,1,2].get j))

/- A genuine source of a one-element oracle list. The witnesses in
the input formula are unrestricted ambient sets; internal countability
is derived using bounded reflection while keeping the actual two reals.
No ambient set of all reals occurs as a parameter of the bounded matrix. -/
include real idx dc ad th in
set_option maxHeartbeats 1600000 in
theorem gh_oracle_list_of_bounded_hits {h : M.Domain → Prop}
    (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0) (xr : M.mem x R)
    (law : ∀ r, M.mem r R → (h r ↔ ∃ t,
      (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1).denote (ja_env_l x) r t)) :
    GhOracleListReads Z w R θ x f g h := by
  let P : BinarySchema 1 := ⟨Definitional.ClosedFormula.of_open ψ cl⟩
  obtain ⟨wh,re⟩ := gh_counted_omega_reals Z real.1
  have xh := re x (fn0_of_function_l K ((real.2 _).mp xr))
  apply gh_oracle_list_of_full_template Z real dc ad th (ghFourReal (ghRealBoundedHit ψ cl))
  intro r rr
  have rh := re r (fn0_of_function_l K ((real.2 _).mp rr))
  let v : Fin 5 → M.Domain := fun j => [r,x,w,f,g].get j
  let a : Fin 3 → Fin 6 := fun j => [0,1,2].get j
  have test t (ht : Kh_counted_d w t) :
      Kh_truth_d R (Kh_counted_d w) (kh_rename_m (Kh_form_m.of_formula_l ψ cl) a)
        (Fin.cases t v) ↔ P.denote (ja_env_l x) r t := by
    let η := ((ja_env_l x).push r).push t
    have eq : Fin.cases t v ∘ a = η.bound :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    rw [kh_rename_truth_l,eq]
    exact (kh_delta0_truth_l Z.1 R gh_hc_trans ψ cl dl η.bound
      (Fin.cases ht (Fin.cases rh (Fin.cases xh (fun j => j.elim0)))) xh).trans
      (BinarySchema.read_open ψ cl (ja_env_l x) r t).symm
  have upper := gh_four_real_truth_dc Z real dc idx (fun _ => id) rr xr (ghRealBoundedHit ψ cl)
  apply (law r rr).trans (Iff.trans ?_ upper.symm)
  constructor
  · intro ex
    obtain ⟨t,ht,hit⟩ := gh_hull_reflect Z real.1 dc ψ cl dl rh xh ex
    exact ⟨t,ht,(test t ht).mpr hit⟩
  · rintro ⟨t,ht,hit⟩
    exact ⟨t,(test t ht).mp hit⟩

#print axioms gh_oracle_list_of_bounded_hits

#print axioms gh_counted_oracle_projective
#print axioms gh_oracle_list_of_counted_search
end UltimateL.Intro.RankMarker
