import UltimateL_WoodinDerivedHCTwoFormula
import UltimateL_CommonOuter
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.SetTheory.DependentChoice

/-! # Same actual reals give the same HC witness test

The real alignment in Steel's Lemma 6.6 is sufficient to reflect a
countable object, not just projective truths about already old objects.
Decode an upper rooted code, read that same real downstairs, and use
the checked truth of the validity test to collapse its lower copy. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (e : FullMap M E)
variable (ZM : M.Models ZF) (ZE : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

private theorem mapFinCases {n : Nat} (x : M.Domain) (r : Fin n → M.Domain) :
    e.map ∘ Fin.cases x r = Fin.cases (e.map x) (e.map ∘ r) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- With a member-full map on the actual real set, every real-quantified
formula reflects. In particular no tree construction is needed for the
real-code validity test in this same-reals comparison. -/
theorem rt_truth_of_full_real_set {A R : M.Domain} {n : Nat}
    (φ : Rt_form_m n) (r : Fin n → M.Domain) :
    Rt_truth_d A R φ r ↔ Rt_truth_d (e.map A) (e.map R) φ (e.map ∘ r) := by
  induction φ with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds i => exact e.mem.symm
  | bounded φ h d =>
    exact delta0_image_l e.map e.inj e.full d (⟨r,fun _ => A⟩ : Env M _)
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | existsR φ ih =>
    constructor
    · rintro ⟨x,hx,hφ⟩
      exact ⟨e.map x,e.mem.mpr hx,mapFinCases e x r ▸ (ih (Fin.cases x r)).mp hφ⟩
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨y,hy,rfl⟩ := (e.full R x).mp hx
      exact ⟨y,hy,(ih (Fin.cases y r)).mpr ((mapFinCases e y r).symm ▸ hφ)⟩
  | forallR φ ih =>
    constructor
    · intro h x hx
      obtain ⟨y,hy,rfl⟩ := (e.full R x).mp hx
      exact mapFinCases e y r ▸ (ih (Fin.cases y r)).mp (h y hy)
    · intro h x hx
      exact (ih (Fin.cases x r)).mpr ((mapFinCases e x r).symm ▸ h _ (e.mem.mpr hx))

include ZM ZE in
private theorem hc_counted_up {ω x : M.Domain} (h : Kh_counted_d ω x) :
    Kh_counted_d (e.map ω) (e.map x) := by
  obtain ⟨T,g,cover⟩ := h
  let ρ : Env M 4 := ⟨fun k => [ω,T,g,x].get k,fun _ => T⟩
  have moved : Kc_cover_d (e.map ω) (e.map T) (e.map g) (e.map x) :=
    (kc_cover_sat_l ZE.1 (image_env_l e.map ρ) (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e.map e.inj e.full (kc_cover_delta_l ..) ρ).mp
        ((kc_cover_sat_l ZM.1 ρ (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr cover))
  exact ⟨e.map T,e.map g,moved⟩

/-- A checked Baire set that is again the actual Baire set captures
every upper HC object. The lower object and its collapse are produced
from a real name, rather than assumed to lie in the range. -/
theorem hc_image_of_full_real_set {ω R : M.Domain}
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) (e.map R)) (dc : Dc_d I ω)
    (x : E.Domain) :
    Kh_counted_d (e.map ω) x ↔ ∃ y, Kh_counted_d ω y ∧ e.map y = x := by
  constructor
  · rintro ⟨T,h,cover⟩
    obtain ⟨z,hz,zw⟩ := ba.1.1.1
    obtain ⟨f,g,idx⟩ := kc_index_exists_l ZM ba.1
    have idxE := idx.image_l ZM ZE e.map e.inj e.full ba.1
    have emptyE t : ¬ E.mem t (e.map z) := fun ht => by
      obtain ⟨a,ha,_⟩ := (e.full z t).mp ht
      exact hz a ha
    have re y : M.mem y R ↔ Fn0_d ω ω y :=
      (ba.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZM),fn0_function_l (ZF.modelsKP ZM)⟩
    have reE y : E.mem y (e.map R) ↔ Fn0_d (e.map ω) (e.map ω) y :=
      (baE.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
    obtain ⟨bE,D,F,real,upper⟩ :=
      kc_object_encode_l ZE baE.1 (e.mem.mpr zw) idxE cover
    obtain ⟨b,hb,be⟩ := (e.full R bE).mp ((reE bE).mpr real.1)
    subst bE
    let row : Fin 3 → M.Domain := fun i => [f,g,b].get i
    have sameRow : e.map ∘ row = fun i => [e.map f,e.map g,e.map b].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    have valid := upper.valid_l ZE (A := e.map R) baE.1 emptyE (e.mem.mpr zw) reE idxE real.1
    have valid' : Rt_truth_d (e.map R) (e.map R) kc_valid_t (e.map ∘ row) :=
      sameRow.symm ▸ valid
    have certified := (rt_truth_of_full_real_set e (A := R) (R := R) kc_valid_t row).mpr valid'
    obtain ⟨y,hy,⟨D',T',F',low⟩⟩ := kc_valid_name_l ZM ba.1 dc hz zw re idx hb certified
    have moved := low.image_l ZM ZE e.map e.inj e.full
    have reflex := (kc_eq_truth_l ZE baE.1 idxE emptyE (e.mem.mpr zw) (A := e.map R)
      (fun r => (reE r).mpr) upper upper).mpr rfl
    exact ⟨y,hy,(kc_eq_truth_l ZE baE.1 idxE emptyE (e.mem.mpr zw) (A := e.map R)
      (fun r => (reE r).mpr) moved upper).mp reflex⟩
  · rintro ⟨y,hy,rfl⟩
    exact hc_counted_up e ZM ZE hy

/-- Steel's full two-predicate witness test reflects in a real-aligned
comparison. Predicate sets are the actual aligned set objects. -/
theorem hc_two_truth_of_full_real_set {ω R A B : M.Domain}
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) (e.map R)) (dc : Dc_d I ω)
    {n : Nat} (φ : HcTwoFormula n) (r : Fin n → M.Domain) :
    φ.truth (Kh_counted_d ω) A B r ↔
      φ.truth (Kh_counted_d (e.map ω)) (e.map A) (e.map B) (e.map ∘ r) := by
  have hit x := hc_image_of_full_real_set e ZM ZE ba baE dc x
  induction φ with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds a i => cases a <;> exact e.mem.symm
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | existsE φ ih =>
    constructor
    · rintro ⟨x,hx,hφ⟩
      exact ⟨e.map x,(hit _).mpr ⟨x,hx,rfl⟩,mapFinCases e x r ▸ (ih (Fin.cases x r)).mp hφ⟩
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨y,hy,rfl⟩ := (hit x).mp hx
      exact ⟨y,hy,(ih (Fin.cases y r)).mpr ((mapFinCases e y r).symm ▸ hφ)⟩

#print axioms hc_image_of_full_real_set
#print axioms hc_two_truth_of_full_real_set
end UltimateL.Intro.WeakCollapse
