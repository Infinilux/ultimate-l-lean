import UltimateL_GenericCover
import YesMetaZFC.Model.Forcing.Closed.Basic
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-!
# From Lemma 2.7 to the upstream countably closed forcing interface

An internal ω-chain has an internally countable range, even over a
nonstandard model. That range is directed by the internal chain theorem.
No iteration over external natural numbers is used here.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M} {P R : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem Side.cond_order (side : Side a I P R) : Cond_order_d M P R P := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun p hp => (side.order p p).mpr ⟨hp, hp, EndExt.refl _ _ _ p⟩
  · intro p q r hp _ hr pq qr
    exact (side.order p r).mpr ⟨hp, hr,
      ((side.order p q).mp pq).2.2.trans ((side.order q r).mp qr).2.2⟩
  · intro p _ h
    exact (KP.mem_irrefl_d K P ((side.order p P).mp h).2.1).elim

theorem Side.closed (data : a.Data I) (side : Side a I P R) :
    Closed_d I P R P a.omega := by
  let ω := a.omega
  have hw : M.IsOmega ω := data.towerData.omega
  have ord := hw.isOrdinal K
  intro f chain
  have fn := chain.1
  obtainₛ D, read := ⟪x ∈ P | ∃ i ∈ ω, entry_sat_l(i, x, f)⟫
  have range (i x) (h : M.PairMember I i x f) : M.mem x D :=
    (read x).mpr ⟨fn.output_mem_of_pairMember h, i, fn.input_mem_of_pairMember h, h⟩
  have fnD : M.IsSetFunctionFromTo I f ω D := by
    refine ⟨fn.1, fn.2.1, ?_⟩
    intro i hi
    obtain ⟨x, _, h⟩ := fn.2.2 i hi
    exact ⟨x, range i x h, h⟩
  have cnt := ZF.ordinal_image_bound_l I Z ord
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) fnD (fun x hx => ((read x).mp hx).2)
  have small : Small I a.kind ω a.delta D := by
    unfold Small
    cases a.kind with
    | full => exact strict_of_bound Z data.regular.isCardinal data.above cnt
    | countable => exact cnt
  obtain ⟨e, _, ew⟩ := hw.1.1
  obtain ⟨x, _, edge⟩ := fn.2.2 e ew
  have dir : DirectedOn M a.delta (V_d I) D := by
    intro X hx Y hy
    obtain ⟨_, i, hi, ix⟩ := (read X).mp hx
    obtain ⟨_, j, hj, jy⟩ := (read Y).mp hy
    have lower := chain_lower_l (side.cond_order C) Z hw chain
    rcases ord.compare_eq_l Z.1 hi hj with h | ij | ji
    · subst j
      cases fn.1.2 i X Y ix jy
      exact ⟨X, hx, EndExt.refl _ _ _ _, EndExt.refl _ _ _ _⟩
    · exact ⟨Y, hy, ((side.order Y X).mp (lower i j X Y ij ix jy)).2.2, EndExt.refl _ _ _ _⟩
    · exact ⟨X, hx, EndExt.refl _ _ _ _, ((side.order X Y).mp (lower j i Y X ji jy ix)).2.2⟩
  obtain ⟨L, hl, lb⟩ := directed_closed_carrier C hw data.above data.regular side.carrier
    small ⟨x, range e x edge⟩ (fun y h => ((read y).mp h).1) dir
  exact ⟨L, hl, fun h => KP.mem_irrefl_d K P (h ▸ hl),
    fun i p ip => (side.order L p).mpr ⟨hl, fn.output_mem_of_pairMember ip, lb p (range i p ip)⟩⟩

end UltimateL.CoveringInternal
