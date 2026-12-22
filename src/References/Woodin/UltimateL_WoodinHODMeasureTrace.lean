import UltimateL_WoodinHODQueryWitness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! The HOD restriction of a measure in the homogeneous tree step of
Goldberg--Hathaway, Lemma 9.2. The ambient measure is required to be
ordinal-definable, not hereditarily ordinal-definable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => kp_pair_l (ZF.modelsKP Z)

private def hf : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

include Z in
/-- A definable measure has an actual set restriction to HOD, even
though it may contain non-HOD sets of its ordinal-coded carrier. -/
theorem hod_measure_trace {U : M.Domain} (od : Od_d U) :
    ∃ V : H.Domain, ∀ s, M.mem s V.val ↔ M.mem s U ∧ Hod_d s := by
  obtainₛ V, read := ⟪s ∈ U | hod_sat_l(s)⟫
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  let φ : UnarySchema 1 := { code := closedₛ (Definitional.Formula.forallE
    (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 2)) (hod_m .newest)))) }
  let ρ : Env M 1 := ⟨fun _ => U, fun _ => U⟩
  have sat v : φ.denote ρ v ↔ ∀ s, M.mem s v ↔ M.mem s U ∧ Hod_d s := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,hod_sat_l]
    rfl
  have defin : Ob_d w V :=
    ob_closed_l Z w φ ρ (fun _ => ob_of_od_l Z w od) fun v =>
      (sat v).trans ⟨fun h => Z.1.eq_of_same_members v V (fun s => (h s).trans (read s).symm),
        fun eq => eq.symm ▸ read⟩
  have odV := (ob_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z))).mp defin
  exact ⟨⟨V,hod_of_od_members Z odV (fun x hx => ((read x).mp hx).2)⟩,read⟩

include Z in
private theorem restrict_ultra {d V : H.Domain} {U : M.Domain}
    (u : Maximal_d (ℳ := M) d.val U)
    (read : ∀ s, M.mem s V.val ↔ M.mem s U ∧ Hod_d s) :
    Maximal_d (ℳ := H) d V := by
  have sub {a b : H.Domain} (s : H.MemberSubset a b) : M.MemberSubset a.val b.val :=
    fun x hx => s ⟨x,hod_transitive_l a.property hx⟩ hx
  have inside {a : H.Domain} : H.mem a V ↔ M.mem a.val U :=
    (read a.val).trans ⟨And.left,fun h => ⟨h,a.property⟩⟩
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z d.val
  let hZF := W
  apply maximal_of_decides_d (ZF.modelsKP W)
  · refine ⟨fun a aV x hx => u.1.1 a.val (inside.mp aV) x.val hx,
      inside.mpr u.1.2.1,
      fun a b ha ab bd => inside.mpr (u.1.2.2.1 a.val b.val (inside.mp ha) (sub ab) (sub bd)),?_⟩
    intro a b aV bV
    obtainₛ c, law := ⟪x ∈ a | x ∈ b⟫
    obtain ⟨r,rU,ra,rb⟩ := u.1.2.2.2 a.val b.val (inside.mp aV) (inside.mp bV)
    have rc : M.MemberSubset r c.val := fun x hx =>
      (law ⟨x,hod_transitive_l a.property (ra x hx)⟩).mpr ⟨ra x hx,rb x hx⟩
    have ca : H.MemberSubset c a := fun x hx => ((law x).mp hx).1
    exact ⟨c,inside.mpr (u.1.2.2.1 r c.val rU rc
      (fun x hx => u.1.1 a.val (inside.mp aV) x (sub ca x hx))),
      ca,fun x hx => ((law x).mp hx).2⟩
  · intro a ha
    obtain ⟨x,hx⟩ := u.2.1 a.val (inside.mp ha)
    exact ⟨⟨x,hod_transitive_l a.property hx⟩,hx⟩
  · intro a b ad law
    have outer x : M.mem x b.val ↔ M.mem x d.val ∧ ¬ M.mem x a.val := by
      constructor
      · intro h
        exact (law ⟨x,hod_transitive_l b.property h⟩).mp h
      · intro h
        exact (law ⟨x,hod_transitive_l d.property h.1⟩).mpr h
    exact (maximal_decides_d (ZF.modelsKP Z) power u (sub ad) outer).imp inside.mpr inside.mpr

include Z in
private theorem restrict_complete {d k V : H.Domain} {U : M.Domain}
    (complete : Ed_complete_d k.val d.val U)
    (read : ∀ s, M.mem s V.val ↔ M.mem s U ∧ Hod_d s) :
    Ed_complete_d k d V := by
  let hZF := W
  let h := hf Z
  intro μ hμ F hF
  have fv : Fn0_d μ.val V.val F.val := fn0_of_function_l (ZF.modelsKP Z)
    (KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val h.inj h.full
      (fn0_function_l (ZF.modelsKP W) hF))
  have fu : Fn0_d μ.val U F.val := fn0_of_function_l (ZF.modelsKP Z)
    ((fn0_function_l (ZF.modelsKP Z) fv).mono_target_l K (fun s hs => ((read s).mp hs).1))
  obtain ⟨r,rU,hr⟩ := complete μ.val hμ F.val fu
  have compare (x : M.Domain) : Ed_all_d μ.val U F.val x ↔ Ed_all_d μ.val V.val F.val x := by
    exact ⟨fun all i hi s hs row => all i hi s ((read s).mp hs).1 row,
      fun all i hi s _ row => all i hi s (fv.bound_l row).2 row⟩
  obtainₛ B, law := ⟪x ∈ d | ed_all_sat_l(μ,V,F,x)⟫ using I
  have image (x : H.Domain) : Ed_all_d μ.val V.val F.val x.val ↔ Ed_all_d μ V F x := by
    transferₛ via (Subtype.val : H.Domain → M.Domain) using
      [h.inj, h.full, Z.1, (ZF.modelsKP W).1] reading ed_all_sat_l
  have eq : r = B.val := Z.1.eq_of_same_members _ _ fun x => by
    refine (hr x).trans ?_
    constructor
    · rintro ⟨xd,all⟩
      exact (law ⟨x,hod_transitive_l d.property xd⟩).mpr ⟨xd,(image _).mp ((compare _).mp all)⟩
    · intro xb
      obtain ⟨xd,all⟩ := (law ⟨x,hod_transitive_l B.property xb⟩).mp xb
      exact ⟨xd,(compare _).mpr ((image _).mpr all)⟩
  have bU : M.mem B.val U := eq ▸ rU
  exact ⟨B,(read B.val).mpr ⟨bU,B.property⟩,law⟩

include Z in
/-- The actual HOD restriction of an OD κ-complete measure is an
ultrafilter and is κ-complete in HOD, with literally the original measure
test on every HOD set. No ambient-Choice or external well-foundedness
hypothesis and no HOD membership assumption on the full ultrafilter. -/
theorem hod_complete_ultrafilter_trace {d k : H.Domain} {U : M.Domain}
    (od : Od_d U) (u : Maximal_d (ℳ := M) d.val U)
    (complete : Ed_complete_d k.val d.val U) :
    ∃ V : H.Domain, (∀ s, M.mem s V.val ↔ M.mem s U ∧ Hod_d s) ∧
      Maximal_d (ℳ := H) d V ∧ Ed_complete_d k d V := by
  obtain ⟨V,read⟩ := hod_measure_trace Z od
  exact ⟨V,read,restrict_ultra Z u read,restrict_complete Z complete read⟩

#print axioms hod_measure_trace
#print axioms hod_complete_ultrafilter_trace
end UltimateL.Intro.RankMarker
