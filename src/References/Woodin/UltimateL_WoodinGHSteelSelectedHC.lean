import UltimateL_WoodinDerivedHCSameReals
import UltimateL_WoodinDerivedHCSavedWitness

/-! # The selected HC domain of the symmetric real set (DMT 6.5–6.6)

HC* in a full symmetric collapse is *not* the ambient HC. It consists
of objects with a rooted code in the bounded-prefix real union. These
objects, and not all ambient countable objects, transport through a
member-full map on that selected real set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax Relative LargeCardinal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}
variable (Z : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

/-- A rooted countable code from the selected real set, with the usual
fixed natural-number indexing. The selected set need not be all the
reals of the ambient model. -/
noncomputable def GhSteelSelectedHC {V : Structure} (w o f g R x : V.Domain) : Prop :=
  ∃ b, V.mem b R ∧ Kh_name_d w o f g b x

/-- Validity of a rooted code is monotone when the quantified reals
are restricted: its only unbounded (real) quantifier excludes a
descending sequence. -/
private theorem gh_steel_valid_restrict {V : Structure} {A R R' : V.Domain}
    (sub : V.MemberSubset R R') (r : Fin 3 → V.Domain)
    (valid : Rt_truth_d A R' kc_valid_t r) : Rt_truth_d A R kc_valid_t r := by
  change _ ∧ (¬ ∃ c, V.mem c R ∧ _)
  change _ ∧ (¬ ∃ c, V.mem c R' ∧ _) at valid
  exact ⟨valid.1,fun ⟨c,hc,h⟩ => valid.2 ⟨c,sub c hc,h⟩⟩

include ZE in
set_option maxHeartbeats 4500000 in
/-- A full map identifies HC* for any fixed selected set of Baire
reals, even when the target has extra reals. The actual lower
Mostowski collapse is recovered; it is not a supplied witness. -/
theorem gh_steel_selected_hc_image {w o f g R B : M.Domain}
    (fullBaire : Baire_d I w B) (small : M.MemberSubset R B)
    (empty : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
    (idx : Kc_index_d I w f g) (dc : Dc_d I w) (x : E.Domain) :
    GhSteelSelectedHC (e.map w) (e.map o) (e.map f) (e.map g) (e.map R) x ↔
      ∃ y, GhSteelSelectedHC w o f g R y ∧ e.map y = x := by
  let hw := fullBaire.1
  let wE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  obtain ⟨B',ba⟩ := baire_exists_l IE ZE wE
  have idxE := idx.image_l Z ZE e.map e.inj e.full hw
  have emptyE z : ¬ E.mem z (e.map o) := by
    intro h
    obtain ⟨y,hy,_⟩ := (e.full o z).mp h
    exact empty y hy
  have real y : M.mem y B ↔ Fn0_d w w y :=
    (fullBaire.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  have realE y : E.mem y B' ↔ Fn0_d (e.map w) (e.map w) y :=
    (ba.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
  have subE : E.MemberSubset (e.map B) B' := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := (e.full B y).mp hy
    exact (realE _).mpr ((rq_fn_image_l Z ZE e.map e.inj e.full w w a).mp ((real a).mp ha))
  have zeroE := e.mem.mpr ow
  constructor
  · rintro ⟨b,bR,D,T,F,cert⟩
    obtain ⟨b₀,hb,rfl⟩ := (e.full R b).mp bR
    have hf := (realE _).mp (subE _ (e.mem.mpr (small b₀ hb)))
    have valid := cert.valid_l ZE (A := e.map B) wE emptyE zeroE realE idxE hf
    let row : Fin 3 → M.Domain := fun i => [f,g,b₀].get i
    have rowE : e.map ∘ row = fun i => [e.map f,e.map g,e.map b₀].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    have down := gh_steel_valid_restrict subE _ valid
    have old := (rt_truth_of_full_real_set e (A := B) (R := B) kc_valid_t row).mpr
      (rowE.symm ▸ down)
    obtain ⟨y,_,D₀,T₀,F₀,low⟩ := kc_valid_name_l Z hw dc empty ow real idx (small _ hb) old
    have lifted := low.image_l Z ZE e.map e.inj e.full
    have sameCode := (kc_eq_truth_l ZE wE idxE emptyE zeroE (A := e.map B)
      (fun q => (realE q).mpr) cert cert).mpr rfl
    exact ⟨y,⟨b₀,hb,D₀,T₀,F₀,low⟩,
      (kc_eq_truth_l ZE wE idxE emptyE zeroE (A := e.map B)
        (fun q => (realE q).mpr) lifted cert).mp sameCode⟩
  · rintro ⟨y,⟨b,hb,D,T,F,cert⟩,rfl⟩
    exact ⟨e.map b,e.mem.mpr hb,e.map D,e.map T,e.map F,cert.image_l Z ZE e.map e.inj e.full⟩

/-- When selecting all reals, the selected domain reduces to actual HC. -/
theorem gh_steel_selected_hc_all {w o f g R : M.Domain}
    (ba : Baire_d I w R) (ow : M.mem o w) (idx : Kc_index_d I w f g) (x : M.Domain) :
    GhSteelSelectedHC w o f g R x ↔ Kh_counted_d w x := by
  constructor
  · rintro ⟨b,_,D,T,F,cert⟩
    exact ⟨T,cert.cover_kp_l (ZF.modelsKP Z)⟩
  · rintro ⟨T,h,cover⟩
    obtain ⟨b,D,F,real,cert⟩ := kc_object_encode_l Z ba.1 ow idx cover
    exact ⟨b,(ba.2 b).mpr (fn0_function_l (ZF.modelsKP Z) real.1),D,T,F,cert⟩

include ZE in
/-- This also preserves the actual two-predicate truth on HC*, not
only membership in the selected countable domain. -/
theorem gh_steel_selected_hc_truth_image {w o f g R B A T : M.Domain}
    (fullBaire : Baire_d I w B) (small : M.MemberSubset R B)
    (empty : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
    (idx : Kc_index_d I w f g) (dc : Dc_d I w)
    {n : Nat} (φ : HcTwoFormula n) (r : Fin n → M.Domain) :
    φ.truth (GhSteelSelectedHC w o f g R) A T r ↔
      φ.truth (GhSteelSelectedHC (e.map w) (e.map o) (e.map f) (e.map g) (e.map R))
        (e.map A) (e.map T) (e.map ∘ r) := by
  have hit := gh_steel_selected_hc_image Z ZE e fullBaire small empty ow idx dc
  have mapCases {n : Nat} (y : M.Domain) (v : Fin n → M.Domain) :
      e.map ∘ Fin.cases y v = Fin.cases (e.map y) (e.map ∘ v) :=
    funext (Fin.cases rfl (fun _ => rfl))
  induction φ with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds b i => cases b <;> exact e.mem.symm
  | neg ψ ih => exact not_congr (ih r)
  | conj ψ χ ih jh => exact and_congr (ih r) (jh r)
  | existsE ψ ih =>
    constructor
    · rintro ⟨x,hx,hφ⟩
      exact ⟨e.map x,(hit _).mpr ⟨x,hx,rfl⟩,
        mapCases x r ▸ (ih (Fin.cases x r)).mp hφ⟩
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨y,hy,rfl⟩ := (hit _).mp hx
      exact ⟨y,hy,(ih (Fin.cases y r)).mpr ((mapCases y r).symm ▸ hφ)⟩

#print axioms gh_steel_selected_hc_image
#print axioms gh_steel_selected_hc_all
#print axioms gh_steel_selected_hc_truth_image
end UltimateL.Intro.RankMarker
