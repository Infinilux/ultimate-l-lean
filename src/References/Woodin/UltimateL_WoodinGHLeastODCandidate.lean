import UltimateL_WoodinGHLowDefinition
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters
import YesMetaZFC.Tactic.Witness.Let

/-! The ordinal-definable choice step of the real-parameter basis proof.
Once a definable class has an actual OD(p) member, its first ordinal
definition code is chosen by bounded separation and wellordering.
This produces a canonical member even if the original class contains
many different members. The complexity of the canonical predicate is
not asserted here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The real parameter p is the only extra source of ordinal-definable
members. Select an actual least code of a member of an arbitrary
fixed formula class. No global external wellordering is used. -/
theorem gh_least_ob_candidate {n : Nat} (φ : UnarySchema n) (ρ : Env M n) (p : M.Domain)
    (hit : ∃ x, Ob_d p x ∧ φ.denote ρ x) :
    ∃ q x, M.IsOrdinal q ∧ Ob_eval_d J q p x ∧ φ.denote ρ x ∧
      (∀ j, M.mem j q → ∀ y, Ob_eval_d J j p y → ¬ φ.denote ρ y) ∧
      (∀ d y, Ob_eval_d J d p y → φ.denote ρ y →
        (∀ i, M.mem i d → ∀ z, Ob_eval_d J i p z → ¬ φ.denote ρ z) → d = q ∧ y = x) := by
  let t (i : Fin n) : Term (n+3) := .bound ⟨i.val+3,by omega⟩
  let body : Formula 1 (n+2) :=
    .existsE (.conj (ob_eval_m (.bound 1) (.bound 2) .newest) (pred_m φ t .newest))
  have closed : body.FreeClosed :=
    ⟨ob_eval_m_freeClosed _ _ _ rfl rfl rfl, pred_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩
  let ψ : UnarySchema (n+1) := ⟨Definitional.ClosedFormula.of_open body closed⟩
  have see (k : M.Domain) : ψ.denote (ρ.push p) k ↔ ∃ x, Ob_eval_d J k p x ∧ φ.denote ρ x := by
    simp only [ψ,body,schema_eval,Definitional.ClosedFormula.erase_of_open,
      Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,ob_eval_sat_l J Z.1,pred_sat_l]
    rfl
  obtain ⟨z,pz,hz⟩ := hit
  obtain ⟨q₀,eval₀⟩ := (ob_code_l J Z).mp pz
  have ord (q y : M.Domain) (ev : Ob_eval_d J q p y) : M.IsOrdinal q :=
    ev.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  have oq₀ := ord q₀ z eval₀
  obtain ⟨s,ss⟩ := KP.exists_successor K q₀
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z ψ (ρ.push p) s
  have read q := (sep q).trans (and_congr Iff.rfl (see q))
  have os := KP.successor_isOrdinal K oq₀ ss
  have q₀A := (read q₀).mpr ⟨ss.predecessor_mem,z,eval₀,hz⟩
  obtain ⟨q,qa,least⟩ := os.least_eq_l Z.1 (fun i h => ((read i).mp h).1) ⟨q₀,q₀A⟩
  obtain ⟨qs,x,qx,hx⟩ := (read q).mp qa
  have oq := os.mem qs
  have no j (jq : M.mem j q) y (jy : Ob_eval_d J j p y) (hy : φ.denote ρ y) : False := by
    have js := os.transitive q qs j jq
    rcases least j ((read j).mpr ⟨js,y,jy,hy⟩) with rfl|qj
    · exact KP.mem_irrefl_d K q jq
    · exact KP.mem_irrefl_d K q (oq.transitive j jq q qj)
  refine ⟨q,x,oq,qx,hx,no,?_⟩
  intro d y dy hy none
  have eq : d = q := by
    rcases KP.ordinal_trichotomy_l K (ord d y dy) oq with same|lt|gt
    · exact same
    · exact (no d lt y dy hy).elim
    · exact (none q gt x qx hx).elim
  exact ⟨eq,ob_eval_unique_l J Z (eq ▸ dy) qx⟩

private noncomputable def gh_ob_rt_m (φ : Rt_form_m 3) : Formula 1 5 :=
  .conj (Formula.subset .newest (.bound 1))
    (rt_lower_m φ .newest (.bound 1) (fun i => [.bound 2,.bound 3,.bound 4].get i))

private theorem gh_ob_rt_closed (φ : Rt_form_m 3) : (gh_ob_rt_m φ).FreeClosed :=
  ⟨(Formula.subset_freeClosed_iff .newest (.bound 1)).mpr ⟨rfl,rfl⟩,
    rt_lower_closed_l φ .newest (.bound 1) (fun i => [.bound 2,.bound 3,.bound 4].get i)
      rfl rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))⟩

private noncomputable def gh_ob_rt_schema (φ : Rt_form_m 3) : UnarySchema 4 :=
  ⟨Definitional.ClosedFormula.of_open (gh_ob_rt_m φ) (gh_ob_rt_closed φ)⟩

include Z in
private theorem gh_ob_rt_read (φ : Rt_form_m 3) (R x f g E : M.Domain) :
    (gh_ob_rt_schema φ).denote (⟨fun j => [R,x,f,g].get j,fun _ => R⟩ : Env M 4) E ↔
      M.MemberSubset E R ∧ Rt_truth_d E R φ (fun i => [x,f,g].get i) := by
  let ρ : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  let t : Fin 3 → Term 5 := fun j => [.bound 2,.bound 3,.bound 4].get j
  have eq : (fun j => (t j).eval (ρ.push E)) = fun j => [x,f,g].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  change _ ↔ _
  have thaw : (gh_ob_rt_schema φ).denote ρ E ↔
      Formula.satisfies (ρ.push E)
        (.conj (Formula.subset .newest (.bound 1)) (rt_lower_m φ .newest (.bound 1) t)) := by
    simp only [gh_ob_rt_schema,gh_ob_rt_m,schema_eval,Definitional.ClosedFormula.erase_of_open]
    rfl
  exact thaw.trans ((Formula.satisfies_conj_iff ..).trans
    (and_congr (Formula.satisfies_subset_iff ..)
      ((rt_lower_sat_l Z.1 φ (ρ.push E) .newest (.bound 1) t).trans
        (Iff.of_eq (congrArg (Rt_truth_d E R φ) eq)))))

/-- Exact real-witness application: as soon as a relative OD member of
the real-formula class is produced, the actual least ordinal-code
member exists. This is first-order canonical selection. The additional
claim that its reading has low complexity still requires the basis
argument; real agreement alone is not used for it. -/
theorem gh_least_ob_real_candidate {R x f g p : M.Domain} (φ : Rt_form_m 3)
    (hit : ∃ E, Ob_d p E ∧ M.MemberSubset E R ∧ Rt_truth_d E R φ (fun i => [x,f,g].get i)) :
    ∃ q E, M.IsOrdinal q ∧ Ob_eval_d J q p E ∧
      M.MemberSubset E R ∧ Rt_truth_d E R φ (fun i => [x,f,g].get i) ∧
      (∀ i, M.mem i q → ∀ U, Ob_eval_d J i p U → M.MemberSubset U R →
        ¬ Rt_truth_d U R φ (fun j => [x,f,g].get j)) := by
  let ρ : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  obtain ⟨q,E,ord,eval,yes,low,_⟩ := gh_least_ob_candidate Z (gh_ob_rt_schema φ) ρ p
    (hit.imp fun u hu => ⟨hu.1,(gh_ob_rt_read Z φ R x f g u).mpr hu.2⟩)
  exact ⟨q,E,ord,eval,(gh_ob_rt_read Z φ R x f g E).mp yes |>.1,
    (gh_ob_rt_read Z φ R x f g E).mp yes |>.2,
    fun i iq U iu ur h => low i iq U iu ((gh_ob_rt_read Z φ R x f g U).mpr ⟨ur,h⟩)⟩

#print axioms gh_least_ob_candidate
#print axioms gh_least_ob_real_candidate
end UltimateL.Intro.RankMarker
