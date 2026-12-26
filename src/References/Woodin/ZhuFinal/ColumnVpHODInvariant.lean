import ColumnVpNormTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_hb_equiv_of_ob {a b : M.Domain} (ab : Ob_d a b) (ba : Ob_d b a) :
    ∀z,Hb_d a z↔Hb_d b z := by
  intro z
  constructor
  · rintro ⟨T,tr,zt,od⟩
    exact ⟨T,tr,zt,fun y yt=>oa_bracket_l.mpr (ob_trans_l Z ba (oa_bracket_l.mp (od y yt)))⟩
  · rintro ⟨T,tr,zt,od⟩
    exact ⟨T,tr,zt,fun y yt=>oa_bracket_l.mpr (ob_trans_l Z ab (oa_bracket_l.mp (od y yt)))⟩

theorem vp_hod_degree_invariant {S w R x y d q q' : M.Domain}
    (real : Baire_d I w R) (ord : ∀z,M.mem z S→M.IsOrdinal z)
    (xr : M.mem x R) (yr : M.mem y R)
    (dx : RelDegree R S x d) (dy : RelDegree R S y d)
    (pair : KPair_d M q S x) (pair' : KPair_d M q' S y) :
    ∀z,Hb_d q z↔Hb_d q' z := by
  obtain ⟨U,seed⟩ := seed_exists Z S x
  obtain ⟨V,seed'⟩ := seed_exists Z S y
  have xy : RelLe S x y := ((dy x).mp ((dx x).mpr ⟨xr,rel_le_refl Z S x⟩)).2
  have yx : RelLe S y x := ((dx y).mp ((dy y).mpr ⟨yr,rel_le_refl Z S y⟩)).2
  have yo := relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair y ((rel_le_seed Z seed).mp yx)
  have xo := relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 y).mp yr)) seed' pair' x ((rel_le_seed Z seed').mp xy)
  exact vp_hb_equiv_of_ob Z (ob_pair_l Z q (ordered_pair_ob Z pair).1 yo pair')
    (ob_pair_l Z q' (ordered_pair_ob Z pair').1 xo pair)

include Z in
/-- Relativized truth depends only on the actual hereditary definability
class; it never compares two ordinal codes syntactically. -/
theorem vp_hod_rel_truth_invariant {a b : M.Domain} (same : ∀z,Hb_d a z↔Hb_d b z)
    {n d : Nat} (φ : Formula 1 n) (ρ : Env M d) (A B : Term d)
    (as' : A.eval ρ=a) (bs' : B.eval ρ=b) (terms : Fin n→Term d) :
    Formula.satisfies ρ (ha_rel_m false φ A terms) ↔ Formula.satisfies ρ (ha_rel_m false φ B terms) := by
  induction φ generalizing d with
  | falsum => rfl
  | truth => rfl
  | mem s t => rfl
  | atom r hr ts => rfl
  | neg φ ih => exact not_congr (ih ρ A B as' bs' terms)
  | conj φ ψ ih jh => exact and_congr (ih ρ A B as' bs' terms) (jh ρ A B as' bs' terms)
  | disj φ ψ ih jh => exact or_congr (ih ρ A B as' bs' terms) (jh ρ A B as' bs' terms)
  | imp φ ψ ih jh => exact imp_congr (ih ρ A B as' bs' terms) (jh ρ A B as' bs' terms)
  | iff φ ψ ih jh => exact iff_congr (ih ρ A B as' bs' terms) (jh ρ A B as' bs' terms)
  | existsE φ ih =>
    simp only [ha_rel_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,ha_sat_l Z.1,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,as',bs']
    exact exists_congr fun z=>and_congr (same z) (ih (ρ.push z) A.weaken B.weaken
      (by rw [Definitional.Term.eval_weaken,as']) (by rw [Definitional.Term.eval_weaken,bs'])
      (Fin.cases .newest (fun i=>(terms i).weaken)))
  | forallE φ ih =>
    simp only [ha_rel_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,ha_sat_l Z.1,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,as',bs']
    exact forall_congr' fun z=>imp_congr (same z) (ih (ρ.push z) A.weaken B.weaken
      (by rw [Definitional.Term.eval_weaken,as']) (by rw [Definitional.Term.eval_weaken,bs'])
      (Fin.cases .newest (fun i=>(terms i).weaken)))

#print axioms vp_hod_degree_invariant
#print axioms vp_hod_rel_truth_invariant
end UltimateL.RouteCol

