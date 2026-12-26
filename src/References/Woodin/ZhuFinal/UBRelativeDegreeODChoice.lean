import UBRelativeDegreeFactor
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem ordered_pair_ob {p a b : M.Domain} (pair : KPair_d M p a b) :
    Ob_d p a ∧ Ob_d p b := by
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  let φ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) (.bound 1) .newest)⟩
  let ψ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) .newest (.bound 1))⟩
  constructor
  · apply ob_closed_l Z p φ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : φ.denote ρ y ↔ ∃ a,KPair_d M p y a := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨z,h⟩ => (J.injective h pair).1,fun h => ⟨b,h.symm ▸ pair⟩⟩
  · apply ob_closed_l Z p ψ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : ψ.denote ρ y ↔ ∃ a,KPair_d M p a y := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨z,h⟩ => (J.injective h pair).2,fun h => ⟨a,h.symm ▸ pair⟩⟩

include Z in
theorem seed_ob {S d T p : M.Domain} (pair : KPair_d M p S d) (seed : Seed (M:=M) S d T) :
    Ob_d p T := by
  obtain ⟨s,b⟩ := ordered_pair_ob Z pair
  let ρ : Env M 2 := ⟨fun i => [S,d].get i,fun _ => d⟩
  let φ : UnarySchema 2 := ⟨closedₛ .existsE (.conj
    (pair0_m .newest (.bound 2) (.bound 3)) (tc_m .newest (.bound 1)))⟩
  apply ob_closed_l Z p φ ρ (Fin.cases s (Fin.cases b (fun i => i.elim0)))
  intro y
  have read : φ.denote ρ y ↔ Seed (M:=M) S d y := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pair0_sat_l Z.1,tc_sat_l]; rfl
  exact read.trans ⟨fun h => h.unique Z seed,fun eq => eq.symm ▸ seed⟩

/-- Local bracket-OD in L(S,d) implies ambient bracket-OD from the
literal ordered pair (S,d), by translation of the original fixed
ordinal evaluation code through the actual local Jensen model. -/
theorem factor_od_transfer {S d T p : M.Domain} (seed : Seed (M:=M) S d T)
    (pair : KPair_d M p S d) (y : (relativeModel Z T).Domain)
    (od : Ob_d (M:=relativeModel Z T) ⟨S,seed.contains_left Z⟩ y) :
    Ob_d p y.val := by
  let L := relativeModel Z T
  let U := la_model_zf_l T Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP U)
  let S' : L.Domain := ⟨S,seed.contains_left Z⟩
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨q,qy⟩ := (ob_code_l I U).mp od
  have oq : L.IsOrdinal q := qy.elim (fun _ h => od_eval_ordinal_l I U h.1)
  have oqM := (KP.kp_ord_image_l (ZF.modelsKP U) K e.map e.inj e.full (a:=q)).mp oq
  have so := (ordered_pair_ob Z pair).1
  have to := seed_ob Z pair seed
  let form : Formula 1 3 := ob_eval_m (.bound 0) (.bound 1) (.bound 2)
  have cl : form.FreeClosed := ob_eval_m_freeClosed _ _ _ rfl rfl rfl
  let slot : Fin 3 → Term 4 := fun i => [.bound 3,.bound 2,.newest].get i
  let φ : UnarySchema 3 := ⟨closedₛ[⟨la_m_freeClosed _ _ rfl rfl,
    la_rel_closed_l form cl (.bound 1) slot rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))⟩]
    .conj (la_m (.bound 1) .newest) (la_rel_m form (.bound 1) slot)⟩
  let ρ : Env M 3 := ⟨fun i => [T,S,q.val].get i,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases to (Fin.cases so (Fin.cases (ob_ordinal_l Z p oqM) (fun i => i.elim0))))
  have eval (z : L.Domain) : Formula.satisfies (ρ.push z.val) (la_rel_m form (.bound 1) slot)
      ↔ Ob_eval_d I q S' z := by
    let η : Env L 3 := ⟨fun i => [q,S',z].get i,fun _ => z⟩
    exact (la_rel_sat_l (ZF.models_kpi_l Z) T seed.transitive form cl η (ρ.push z.val)
      (.bound 1) slot rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))).trans
      (ob_eval_sat_l I U.1 η (.bound 0) (.bound 1) (.bound 2))
  have matrix a : φ.denote ρ a ↔ La_d T a ∧
      Formula.satisfies (ρ.push a) (la_rel_m form (.bound 1) slot) := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,la_sat_l K]
    rfl
  intro a
  constructor
  · intro h
    obtain ⟨alive,hit⟩ := (matrix a).mp h
    let a' : L.Domain := ⟨a,alive⟩
    have yes := (eval a').mp hit
    exact congrArg (fun z : L.Domain => z.val) (ob_eval_unique_l I U yes qy)
  · rintro rfl
    exact (matrix y.val).mpr ⟨y.property,(eval y).mpr qy⟩

/-- Canonical choice only among actual ordinal-definable witnesses.
The factor degree is a literal set parameter, not a selected real. -/
set_predicate DegreeODPick / degreeODPick_m (S P Y d y) in M using J, Z.1 :=
  ⟪y ∈ Y ∧ rd_entry0_sat_l(d,y,P) ∧ ∃ p q,
    kpair0_sat_l(p,S,d) ∧ Ob_eval_d(q,p,y) ∧
    ∀ r ∈ q, ∀ z ∈ Y, rd_entry0_sat_l(d,z,P) → ¬ Ob_eval_d(r,p,z)⟫

theorem degree_od_pick {S P Y d : M.Domain}
    (witness : ∃ y,M.mem y Y ∧ Rd_entry_d d y P ∧
      ∃ p,KPair_d M p S d ∧ Ob_d p y) :
    ∃ y,DegreeODPick Z S P Y d y := by
  obtain ⟨y,yY,dy,p,pair,od⟩ := witness
  obtain ⟨q,code⟩ := (ob_code_l J Z).mp od
  have ord : M.IsOrdinal q := code.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  let ρ : Env M 4 := ⟨fun i => [Y,d,P,p].get i,fun _ => p⟩
  let φ : UnarySchema 4 := ⟨closedₛ Formula.existsMem (.bound 1)
    (.conj (rd_entry0_m (.bound 3) .newest (.bound 4))
      (ob_eval_m (.bound 1) (.bound 5) .newest))⟩
  have read r : φ.denote ρ r ↔ ∃ a,M.mem a Y ∧ Rd_entry_d d a P ∧ Ob_eval_d J r p a := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,
      ob_eval_sat_l J Z.1]; rfl
  obtain ⟨r,_,rr,least⟩ := ZF.ordinal_min_l Z φ ρ ord ((read q).mpr ⟨y,yY,dy,code⟩)
  obtain ⟨a,aY,da,ra⟩ := (read r).mp rr
  exact ⟨a,aY,da,p,r,pair,ra,fun z zr b bY db bz => least z zr ((read z).mpr ⟨b,bY,db,bz⟩)⟩

theorem degree_od_pick_unique {S P Y d a b : M.Domain}
    (ha : DegreeODPick Z S P Y d a) (hb : DegreeODPick Z S P Y d b) : a=b := by
  obtain ⟨aY,da,p,q,pa,qa,ma⟩ := ha
  obtain ⟨bY,db,p',r,pb,rb,mb⟩ := hb
  obtain rfl := kpair_unique_l M Z.1 pa pb
  have oq : M.IsOrdinal q := qa.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  have or : M.IsOrdinal r := rb.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
  · exact ob_eval_unique_l J Z qa (eq.symm ▸ rb)
  · exact (mb q lt a aY da qa).elim
  · exact (ma r gt b bY db rb).elim

/-- Actual set-valued choice from a bounded relation of local OD
witnesses. No AC over the relative degree quotient is used. -/
theorem degree_od_uniformize {S P D Y : M.Domain}
    (witness : ∀ d,M.mem d D → ∃ y,M.mem y Y ∧ Rd_entry_d d y P ∧
      ∃ p,KPair_d M p S d ∧ Ob_d p y) :
    ∃ F,M.IsSetFunctionFromTo J F D Y ∧
      ∀ d y,Rd_entry_d d y F → Rd_entry_d d y P := by
  obtainₛ (point) F,ff,read := ⟪d ∈ D ↦ y ∈ Y | DegreeODPick(S,P,Y,d,y)⟫ using J
  case value =>
    intro d dd
    obtain ⟨y,pick⟩ := degree_od_pick Z (witness d dd)
    exact ⟨y,pick.1,pick,fun b hb => degree_od_pick_unique Z pick hb⟩
  exact ⟨F,ff,fun d y dy => ((read d y).mp dy).2.2.1⟩

#print axioms degree_od_uniformize
#print axioms factor_od_transfer
end UltimateL.HODSeat.RelativeDegree
