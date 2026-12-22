import UltimateL_SideFacts
import UltimateL_DenseHistory

/-!
# Full side forcing adds no shorter ordinal sequences of old elements

The core here proves the upstream dense-intersection predicate at all
μ < δ, not just ω. Directed closure applies to every nonempty prefix
image. A fallback in the preliminary recursion (always p) does not
destroy directedness; hence every stage admits a real choice.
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
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem SideFacts.history_bound (data : a.Data I) (side : SideFacts C a P R)
    (kind : a.kind = .full) {μ p f : M.Domain} (hm : M.mem μ a.delta)
    (hp : M.mem p P) (hn : p ≠ P) (seq : M.IsSequenceOfLength I f μ)
    (bounded : ∀ i x, Entry_d M i x f → M.mem x P ∧ Entry_d M x p R)
    (desc : ∀ i j x y, M.mem i j → Entry_d M i x f → Entry_d M j y f →
      y = p ∨ Entry_d M y x R) :
    ∃ L, Below_d M P R P L p ∧ ∀ i x, Entry_d M i x f → Entry_d M L x R := by
  classical
  have O := side.forcing
  by_cases nonempty : ∃ x i, Entry_d M i x f
  case neg => exact ⟨p, below_refl_l O hp hn, fun i x h => (nonempty ⟨x, i, h⟩).elim⟩
  obtain ⟨x, i, ix⟩ := nonempty
  obtainₛ D, read := ⟪x ∈ P | ∃ i ∈ μ, entry_sat_l(i, x, f)⟫
  have range (i x) (h : Entry_d M i x f) : M.mem x D :=
    (read x).mpr ⟨(bounded i x h).1, i, (seq.2.2 i).mpr ⟨x, h⟩, h⟩
  have fnD : M.IsSetFunctionFromTo I f μ D := by
    refine ⟨seq.2.1, seq.2.2, fun j hj => ?_⟩
    obtain ⟨y, h⟩ := (seq.2.2 j).mp hj
    exact ⟨y, range j y h, h⟩
  have small : Small I a.kind a.omega a.delta D := by
    rw [kind]
    exact strict_of_bound Z data.regular.isCardinal hm
      (ZF.ordinal_image_bound_l I Z seq.1 (ZF.exists_inclusionInjection Z I (fun _ h => h))
        fnD (fun y hy => ((read y).mp hy).2))
  have compare j k Y W (jy : Entry_d M j Y f) (kw : Entry_d M k W f) (jk : M.mem j k) :
      Entry_d M Y W R ∨ Entry_d M W Y R := by
    rcases desc j k Y W jk jy kw with eq | s
    · exact Or.inl (eq.symm ▸ (bounded j Y jy).2)
    · exact Or.inr s
  have dir : DirectedOn M a.delta (V_d I) D := by
    intro Y hy W hw
    obtain ⟨_, j, hj, jy⟩ := (read Y).mp hy
    obtain ⟨_, k, hk, kw⟩ := (read W).mp hw
    have comparable : Entry_d M Y W R ∨ Entry_d M W Y R := by
      rcases seq.1.compare_eq_l Z.1 hj hk with eq | jk | kj
      · subst k
        cases seq.2.1.2 j Y W jy kw
        exact Or.inl (O.refl Y (bounded j Y jy).1)
      · exact compare j k Y W jy kw jk
      · exact (compare k j W Y kw jy kj).symm
    rcases comparable with yw | wy
    · exact ⟨Y, hy, EndExt.refl _ _ _ _, ((side.order Y W).mp yw).2.2⟩
    · exact ⟨W, hw, ((side.order W Y).mp wy).2.2, EndExt.refl _ _ _ _⟩
  obtain ⟨L, hl, lb⟩ := side.bound data D small ⟨x,range i x ix⟩
    (fun y h => ((read y).mp h).1) dir
  have down j y (h : Entry_d M j y f) : Entry_d M L y R := lb y (range j y h)
  exact ⟨L, ⟨hl, fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hl),
    O.trans L x p hl (bounded i x ix).1 hp (down i x ix) (bounded i x ix).2⟩, down⟩

theorem Side.history_bound (data : a.Data I) (side : Side a I P R)
    (kind : a.kind = .full) {μ p f : M.Domain} (hm : M.mem μ a.delta)
    (hp : M.mem p P) (hn : p ≠ P) (seq : M.IsSequenceOfLength I f μ)
    (bounded : ∀ i x, Entry_d M i x f → M.mem x P ∧ Entry_d M x p R)
    (desc : ∀ i j x y, M.mem i j → Entry_d M i x f → Entry_d M j y f →
      y = p ∨ Entry_d M y x R) :
    ∃ L, Below_d M P R P L p ∧ ∀ i x, Entry_d M i x f → Entry_d M L x R :=
  (side.facts C).history_bound C data kind hm hp hn seq bounded desc

theorem SideFacts.distributive (data : a.Data I) (side : SideFacts C a P R)
    (kind : a.kind = .full) {μ : M.Domain} (hm : M.mem μ a.delta) :
    Distributive_d (M := M) P R P μ := by
  intro H p dense lower hp hn
  have O := side.forcing
  have ord := data.regular.isCardinal.1.mem hm
  obtain ⟨F, seq, steps⟩ := dense_history C ord P R p H
  have bounded i x (h : Entry_d M i x F) : M.mem x P ∧ Entry_d M x p R := by
    obtain ⟨_, _, hit | miss⟩ := steps i x h
    · exact ⟨hit.1, hit.2.1⟩
    · exact miss.2.symm ▸ And.intro hp (O.refl p hp)
  have desc i j x y (ij : M.mem i j) (ix : Entry_d M i x F) (jy : Entry_d M j y F) :
      y = p ∨ Entry_d M y x R := by
    obtain ⟨_, cut, hit | miss⟩ := steps j y jy
    · exact Or.inr (hit.2.2.1 i x ((cut.2 i x).mpr ⟨ij, ix⟩))
    · exact Or.inl miss.2
  obtain ⟨L, hl, down⟩ := side.history_bound C data kind hm hp hn seq bounded desc
  refine ⟨L, hl, fun i hi => ?_⟩
  obtain ⟨x, ix⟩ := (seq.2.2 i).mp hi
  refine lower i hi x L (bounded i x ix).1 ⟨hl.1, hl.2.1, down i x ix⟩ ?_
  obtain ⟨f, cut, hit⟩ := steps i x ix
  have fst := seq.restriction hi cut
  rcases hit with hit | miss
  · obtain ⟨t, dom, tx⟩ := hit.2.2.2
    have eq := C.1.eq_of_same_members t i (fun j => (dom j).trans (fst.2.2 j).symm)
    exact eq ▸ tx
  · have idelta := data.regular.isCardinal.1.transitive μ hm i hi
    have embed j y (h : Entry_d M j y f) := ((cut.2 j y).mp h).2
    obtain ⟨r, hr, below⟩ := side.history_bound C data kind idelta hp hn fst
      (fun j y h => bounded j y (embed j y h))
      (fun j k y z jk jy kz => desc j k y z jk (embed j y jy) (embed k z kz))
    obtain ⟨q, qr, iq⟩ := dense i hi r hr
    exact (miss.1 q qr.1 ⟨O.trans q r p qr.1 hr.1 hp qr.2.2 hr.2.2,
      fun j y jy => O.trans q r y qr.1 hr.1 (bounded j y (embed j y jy)).1 qr.2.2 (below j y jy),
      i, fst.2.2, iq⟩).elim

theorem Side.distributive (data : a.Data I) (side : Side a I P R)
    (kind : a.kind = .full) {μ : M.Domain} (hm : M.mem μ a.delta) :
    Distributive_d (M := M) P R P μ :=
  (side.facts C).distributive C data kind hm

end UltimateL.CoveringInternal
