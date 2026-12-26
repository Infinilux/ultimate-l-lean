import UBDerivedDegreeCounted
import UBPointedPosetAbsolute
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2000000

include Z ZE in
/-- Upward definability is justified only for a literally definable
ground class. The old OD code is evaluated in that class, not as
the same code in the forcing extension's full universe. -/
theorem vp_ground_od_up (e : FullMap M E) {U p y : M.Domain} {T : E.Domain}
    (ords : ∀ a,E.IsOrdinal a→∃ i,e.map i=a)
    (tr : M.TransitiveSet U) (all : ∀ a,La_d U a)
    (uo : Ob_d T (e.map U)) (po : Ob_d T (e.map p))
    (od : Ob_d p y) : Ob_d T (e.map y) := by
  let V := relativeModel ZE (e.map U)
  have tr' := image_transitive_l e.map e.full tr
  let W := la_model_zf_l (e.map U) ZE tr'
  let L := kp_pair_l (ZF.modelsKP W)
  have la a : La_d (e.map U) (e.map a) := (vp_la_image_iff ZE Z e ords).mp (all a)
  let j : FullMap M V := ⟨fun a=>⟨e.map a,la a⟩,fun _ _ eq=>e.inj (congrArg Subtype.val eq),
    fun a z=>⟨fun h=>by
      obtain ⟨x,xa,eq⟩ := (e.full a z.val).mp h
      exact ⟨x,xa,Subtype.ext eq⟩,
      fun ⟨x,xa,eq⟩=>show E.mem z.val (e.map a) from (congrArg Subtype.val eq) ▸ e.mem.mpr xa⟩⟩
  have onto : Function.Surjective j.map := by
    intro z
    obtain ⟨a,eq⟩ := la_full_image_contains Z ZE e ords z.property
    exact ⟨a,Subtype.ext eq⟩
  obtain ⟨q,code⟩ := (ob_code_l J Z).mp od
  have oq : M.IsOrdinal q := code.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  have oq' : E.IsOrdinal (e.map q) := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp oq
  let form : Formula 1 3 := ob_eval_m (.bound 0) (.bound 1) (.bound 2)
  have cl : form.FreeClosed := ob_eval_m_freeClosed _ _ _ rfl rfl rfl
  let slot : Fin 3 → Term 4 := fun i=>[.bound 3,.bound 2,.newest].get i
  let φ : UnarySchema 3 := ⟨closedₛ[⟨la_m_freeClosed _ _ rfl rfl,
    la_rel_closed_l form cl (.bound 1) slot rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))⟩]
    .conj (la_m (.bound 1) .newest) (la_rel_m form (.bound 1) slot)⟩
  let ρ : Env E 3 := ⟨fun i=>[e.map U,e.map p,e.map q].get i,fun _=>T⟩
  apply ob_closed_l ZE T φ ρ (Fin.cases uo (Fin.cases po (Fin.cases (ob_ordinal_l ZE T oq') (fun i=>i.elim0))))
  have eval (a : M.Domain) :
      Formula.satisfies (ρ.push (e.map a)) (la_rel_m form (.bound 1) slot) ↔ Ob_eval_d J q p a := by
    let η : Env M 3 := ⟨fun i=>[q,p,a].get i,fun _=>a⟩
    have rel := la_rel_sat_l (ZF.models_kpi_l ZE) (e.map U) tr' form cl
      (image_env_l j.map η) (ρ.push (e.map a)) (.bound 1) slot rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
    exact rel.trans ((full_surj_truth j onto form η).trans (ob_eval_sat_l J Z.1 η (.bound 0) (.bound 1) (.bound 2)))
  have matrix a : φ.denote ρ a ↔ La_d (e.map U) a ∧
      Formula.satisfies (ρ.push a) (la_rel_m form (.bound 1) slot) := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,la_sat_l KE]
    rfl
  intro a
  constructor
  · intro h
    obtain ⟨alive,hit⟩ := (matrix a).mp h
    obtain ⟨a₀,rfl⟩ := la_full_image_contains Z ZE e ords alive
    exact congrArg e.map (ob_eval_unique_l J Z ((eval a₀).mp hit) code)
  · rintro rfl
    exact (matrix (e.map y)).mpr ⟨la y,(eval y).mpr code⟩

include Z ZE in
theorem vp_ground_hod_up (e : FullMap M E) {U p y : M.Domain} {T : E.Domain}
    (ords : ∀ a,E.IsOrdinal a→∃ i,e.map i=a)
    (tr : M.TransitiveSet U) (all : ∀ a,La_d U a)
    (uo : Ob_d T (e.map U)) (po : Ob_d T (e.map p))
    (hod : Hb_d p y) : Hb_d T (e.map y) := by
  obtain ⟨A,atr,ya,law⟩ := hod
  refine ⟨e.map A,image_transitive_l e.map e.full atr,e.mem.mpr ya,?_⟩
  intro b ba
  obtain ⟨b₀,b₀a,rfl⟩ := (e.full A b).mp ba
  exact oa_bracket_l.mpr (vp_ground_od_up Z ZE e ords tr all uo po (oa_bracket_l.mp (law b₀ b₀a)))

#print axioms vp_ground_od_up
#print axioms vp_ground_hod_up
end UltimateL.HODSeat.RelativeDegree.Vopenka
