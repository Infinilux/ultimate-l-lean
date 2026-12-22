import UltimateL_WoodinBridge
import UltimateL_WoodinUniform

/-!
Woodin 2019, §2.7(1): bridge lemmas connecting `uniform_rank`, `BoundedCode`,
`DefinedOn`, `CodedWitness`, and `CodedDescent` without assuming external
well-foundedness or standard `ω`.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

universe u

section UniformAndDefinedOn
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Any `BoundedCode` witness `(q, α, X)` yields a `DefinedOn` witness on `X`
using the fixed decoding formula `decode`. -/
theorem definedOn_of_boundedCode_witness {q α X x : M.Domain}
    (oq : M.IsOrdinal q) (qX : M.mem q X) (xX : M.mem x X) (v : V_d I α X)
    (unique : ∀ y, M.mem y X →
      (Formula.satisfies (((⟨fun _ => q, fun _ => q⟩ : Env M 1).push y).push X)
        (lr_rel_m decode .newest (fun i => .bound i.succ)) ↔ y = x)) :
    DefinedOn (M := M) X x := by
  refine ⟨xX, q, oq, qX, decode, decode_closed, ?_⟩
  intro y hy z
  let ne : Nonempty {b // M.mem b X} := ⟨⟨q, qX⟩⟩
  let η : Env (rt_model_l X ne) 2 :=
    ⟨Fin.cases ⟨y, hy⟩ (fun _ => ⟨q, qX⟩), fun _ => ⟨q, qX⟩⟩
  let σ : Env M 2 := (⟨fun _ => q, fun _ => q⟩ : Env M 1).push y
  let ρ : Env M 2 := ⟨fun i => [q, z].get i, fun _ => q⟩
  have hσ := sc_relative_sat_l (v_transitive_l I v) ne decode decode_closed η
    (σ.push X) .newest (fun i => .bound i.succ) rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have hρ := sc_relative_sat_l (v_transitive_l I v) ne decode decode_closed η
    ((ρ.push y).push X) .newest (fun i => .bound i.succ.castSucc) rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  exact hρ.trans (hσ.symm.trans (unique y hy))

/-- A `BoundedCode` for `x` provides a rank level `X = V_α` on which `x` is
`DefinedOn`. -/
theorem exists_definedOn_V_of_boundedCode {x : M.Domain} (h : BoundedCode Z x) :
    ∃ α X, V_d I α X ∧ DefinedOn (M := M) X x := by
  obtain ⟨q, α, X, oq, v, qX, xX, unique⟩ := h
  exact ⟨α, X, v, definedOn_of_boundedCode_witness Z oq qX xX v unique⟩

/-- A `BoundedCode` witness directly yields `Od_d`. -/
theorem od_of_boundedCode {x : M.Domain} (h : BoundedCode Z x) : Od_d (M := M) x :=
  (od_iff_boundedCode Z).mpr h

/-- Using a reflecting rank `X = V_α` for `decode`, any ordinal code `q ∈ α`
evaluating to `x` yields both `BoundedCode` and `DefinedOn X x`. -/
theorem boundedCode_of_uniform_witness {α X q x : M.Domain}
    (v : V_d I α X) (reflect : Lr_reflect_d decode X)
    (hx : M.mem x X) (hq : M.mem q α) (ev : Od_eval_d I q x) :
    BoundedCode Z x := by
  have oq : M.IsOrdinal q := od_eval_ordinal_l I Z ev
  have qX : M.mem q X := ZF.v_ordinal_mem_l I Z v hq
  refine ⟨q, α, X, oq, v, qX, hx, ?_⟩
  intro y hy
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  refine (reflect (ρ.push y) (Fin.cases hy (Fin.cases qX (fun i => i.elim0)))).symm.trans ?_
  exact (od_eval_sat_l I Z.1 (ρ.push y) (.bound 1) .newest).trans
    ⟨fun h => od_eval_unique_l I Z h ev, fun e => show Od_eval_d I q y from e.symm ▸ ev⟩

/-- From a reflecting rank `X = V_α` for `decode`, any ordinal code `q ∈ α`
evaluating to `x ∈ X` gives `DefinedOn X x`. -/
theorem definedOn_of_uniform_witness {α X q x : M.Domain}
    (v : V_d I α X) (reflect : Lr_reflect_d decode X)
    (hx : M.mem x X) (hq : M.mem q α) (ev : Od_eval_d I q x) :
    DefinedOn (M := M) X x := by
  have oq : M.IsOrdinal q := od_eval_ordinal_l I Z ev
  have qX : M.mem q X := ZF.v_ordinal_mem_l I Z v hq
  refine definedOn_of_boundedCode_witness Z oq qX hx v ?_
  intro y hy
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  refine (reflect (ρ.push y) (Fin.cases hy (Fin.cases qX (fun i => i.elim0)))).symm.trans ?_
  exact (od_eval_sat_l I Z.1 (ρ.push y) (.bound 1) .newest).trans
    ⟨fun h => od_eval_unique_l I Z h ev, fun e => show Od_eval_d I q y from e.symm ▸ ev⟩

/-- Uniform rank bound strengthened with `DefinedOn` on the single reflecting
rank `X = V_α` for every OD element `x ∈ A`. -/
theorem uniform_rank_definedOn (A : M.Domain) :
    ∃ α X, V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧
      Lr_reflect_d decode X ∧
      ∀ x, M.mem x A →
        (Od_d (M := M) x ↔
          ∃ q, M.mem q α ∧ Od_eval_d I q x ∧ DefinedOn (M := M) X x) := by
  obtain ⟨α, X, v, lim, ax, reflect, hcod⟩ := uniform_rank Z A
  refine ⟨α, X, v, lim, ax, reflect, ?_⟩
  intro x hx
  have hxX : M.mem x X := v_transitive_l I v A ax x hx
  constructor
  · intro od
    obtain ⟨q, hq, ev⟩ := (hcod x hx).mp od
    exact ⟨q, hq, ev, definedOn_of_uniform_witness Z v reflect hxX hq ev⟩
  · rintro ⟨q, hq, ev, _⟩
    exact (hcod x hx).mpr ⟨q, hq, ev⟩

/-- `DefinedOn` implies membership in the defining level. -/
theorem DefinedOn.mem {Y x : M.Domain} (h : DefinedOn (M := M) Y x) : M.mem x Y := h.1

/-- `DefinedOn` witnesses include an ordinal parameter inside the level. -/
theorem DefinedOn.exists_param {Y x : M.Domain} (h : DefinedOn (M := M) Y x) :
    ∃ q, M.IsOrdinal q ∧ M.mem q Y := by
  obtain ⟨_, q, oq, hq, _⟩ := h
  exact ⟨q, oq, hq⟩

/-- Any two `DefinedOn` witnesses on the same level `Y` that pick out elements
by the same formula and parameter agree on the defined element. -/
theorem definedOn_unique_param {Y q x₁ x₂ : M.Domain} {φ : Formula 1 2}
    (hx₁ : M.mem x₁ Y)
    (law₁ : ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q, z].get i, fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x₁))
    (law₂ : ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q, z].get i, fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x₂)) :
    x₁ = x₂ :=
  (law₂ x₁ hx₁ q).mp ((law₁ x₁ hx₁ q).mpr rfl)

include Z in
/-- If a `Ja_d` level `Y` carries `DefinedOn Y x` and is OD in `M`, then `x` is
OD in `M`. -/
theorem od_of_definedOn_level {Y x : M.Domain}
    (odY : Od_d (M := M) Y) (defn : DefinedOn (M := M) Y x) : Od_d (M := M) x :=
  od_of_level Z odY defn

/-- `uniform_rank` specialized to a real set `R`: every OD real in `R` has a
uniform ordinal code below a single limit ordinal `α` and a `BoundedCode`
inside `X = V_α`. -/
theorem uniform_boundedCode (A : M.Domain) :
    ∃ α X, V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧
      Lr_reflect_d decode X ∧
      ∀ x, M.mem x A → (Od_d (M := M) x ↔ ∃ q, M.mem q α ∧ Od_eval_d I q x) ∧
        (Od_d (M := M) x → BoundedCode Z x) := by
  obtain ⟨α, X, v, lim, ax, reflect, hcod⟩ := uniform_rank Z A
  refine ⟨α, X, v, lim, ax, reflect, ?_⟩
  intro x hx
  have hxX : M.mem x X := v_transitive_l I v A ax x hx
  refine ⟨hcod x hx, ?_⟩
  intro od
  obtain ⟨q, hq, ev⟩ := (hcod x hx).mp od
  exact boundedCode_of_uniform_witness Z v reflect hxX hq ev

end UniformAndDefinedOn

section CodedWitnessAndDescent
variable {H : Structure.{0}} (Z : H.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)

/-- Extract the underlying `DefinedOn` witness from a `CodedWitness`. -/
theorem CodedWitness.definedOn {w r x : K.Domain}
    (h : CodedWitness Z d k w r x) : ∃ Y, DefinedOn (M := H) Y x.val := by
  obtain ⟨_, _, _, Y, _, _, _, _, _, _, _, defn, _⟩ := h
  exact ⟨Y, defn⟩

/-- Extract the underlying `Seed` witness from a `CodedWitness`. -/
theorem CodedWitness.seed {w r x : K.Domain}
    (h : CodedWitness Z d k w r x) :
    ∃ B T, H.MemberSubset B r.val ∧ Seed (M := H) B r.val T := by
  obtain ⟨B, T, _, _, _, sub, _, s, _⟩ := h
  exact ⟨B, T, sub, s⟩

/-- Extract the `LevelODAt` witness from a `CodedWitness`. -/
theorem CodedWitness.levelODAt {w r x : K.Domain}
    (h : CodedWitness Z d k w r x) :
    ∃ B T Y, Seed (M := H) B r.val T ∧ LevelODAt Z d k B r.val T Y := by
  obtain ⟨B, T, _, Y, _, _, _, s, _, _, _, _, od⟩ := h
  exact ⟨B, T, Y, s, od⟩

/-- Extract the `Ja_d` level and surjection from a `CodedWitness`. -/
theorem CodedWitness.level {w r x : K.Domain}
    (h : CodedWitness Z d k w r x) :
    ∃ T β Y f,
      H.IsSetFunctionFromTo I f r.val β ∧
      H.IsSetSurjectiveOnto I f r.val β ∧
      Ja_d (M := H) T β Y ∧ DefinedOn (M := H) Y x.val := by
  obtain ⟨_, T, β, Y, f, _, _, _, fn, onto, lev, defn, _⟩ := h
  exact ⟨T, β, Y, f, fn, onto, lev, defn⟩

/-- `CodedWitness` yields `ODCapture` in the cut for any real in `r`. -/
theorem CodedWitness.odCapture {w r g x : K.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP k)) w r) (good : TopGamma (M := K) w r g)
    (hx : K.mem x r) (h : CodedWitness Z d k w r x) :
    ODCapture k r g x :=
  (capture_iff_od k real hx).mp (h.capture Z d k real good hx)

/-- `CodedDescent` directly rules out any `Obstruction`. -/
theorem not_obstruction_of_coded_descent (descent : CodedDescent) : ¬ Obstruction := by
  rintro ⟨V, C, cnt, u, w, R, A, S, hr, sub, ub, t, d, k, uk,
    v, r, g, real, good, x, hx, out, od, no⟩
  apply no
  apply (capture_iff_od _ real hx).mp
  by_cases con : L_d (M := d.model _) x
  · exact capture_constructible _ good con
  · have code := descent V C cnt u w R A S hr sub ub t d k uk v r real x hx con out od
    exact code.capture _ _ _ real good hx

/-- `CodedDescent` implies `WoodinPointwise`. -/
theorem woodin_of_coded_descent (descent : CodedDescent) : WoodinPointwise :=
  woodin_iff_no_obstruction.mpr (not_obstruction_of_coded_descent descent)

/-- Direct contrapositive: any `Obstruction` provides a nonconstructible real in
the reflected cut for which no `CodedWitness` exists. -/
theorem no_codedWitness_of_gap {V : Structure.{0}} (C : V.Models ZFC)
    {_w R A S : V.Domain} (t : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)))
    (k : (d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))).Models ZFC)
    (gap : Gap C t d k) :
    ∃ v r x,
      Baire_d (pairs k) v r ∧
      (d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))).mem x r ∧
      ¬ L_d (M := d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))) x ∧
      V.mem x.val.val.val R ∧
      Od_d (M := relativeModel (ZFC.models_zf_l C) S) x.val.val ∧
      ¬ CodedWitness (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))
          d (ZFC.models_zf_l k) v r x := by
  obtain ⟨v, r, g, real, good, x, hx, out, od, no⟩ := gap
  have nonL :
      ¬ L_d (M := d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))) x := by
    intro con
    exact no ((capture_iff_od _ real hx).mp (capture_constructible _ good con))
  refine ⟨v, r, x, real, hx, nonL, out, od, ?_⟩
  intro cw
  exact no (cw.odCapture _ _ _ real good hx)

end CodedWitnessAndDescent

#print axioms definedOn_of_boundedCode_witness
#print axioms uniform_rank_definedOn
#print axioms uniform_boundedCode
#print axioms not_obstruction_of_coded_descent
#print axioms no_codedWitness_of_gap
end UltimateL.Intro.RankMarker
