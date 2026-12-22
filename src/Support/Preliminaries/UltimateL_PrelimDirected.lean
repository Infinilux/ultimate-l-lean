import UltimateL_PrelimPoset

/-! # Internal directed unions of elementary submodels (§2.2)
Finite parameters here means *finite in M*. A binary-directed family that
is a set of M contains a stage covering every internally finite parameter
tuple from its union. No external well-foundedness or ω-standardness
assumption is used. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (zf : M.Models ZF) {ω δ A W X C R D : M.Domain}

/-- Inclusion-directedness for a nonempty family coded in M. -/
def DirectedFamily (M : Structure.{u}) (D : M.Domain) : Prop :=
  (∃ Y, M.mem Y D) ∧ ∀ Y Z, M.mem Y D → M.mem Z D →
    ∃ H, M.mem H D ∧ Sub M Y H ∧ Sub M Z H

theorem pred_unique (he : Extensional M) {c d S : M.Domain}
    (p : Spred_d I c A W R) (q : Spred_d I d A W S) : c = d ∧ R = S := by
  have rel (x y) := (p.2.2 x y).trans (q.2.2 x y).symm
  have rs : R = S := by
    apply he.eq_of_same_members
    intro t
    constructor
    · intro ht
      obtain ⟨x, y, h⟩ := p.1.2.2.1 t ht
      obtain ⟨t', h', hts⟩ := (rel x y).mp ⟨t, h, ht⟩
      exact I.unique h' h ▸ hts
    · intro ht
      obtain ⟨x, y, h⟩ := q.1.2.2.1 t ht
      obtain ⟨t', h', htr⟩ := (rel x y).mpr ⟨t, h, ht⟩
      exact I.unique h' h ▸ htr
  subst S
  exact ⟨I.unique p.1.1 q.1.1, rfl⟩

theorem InternalElem.fixed {c : M.Domain} (he : Extensional M)
    (p : Spred_d I c A W R) (e : InternalElem I ω A W X) :
    ∃ d S, Ssub_d I c d A R X S ∧ Selem_d I ω c d := by
  obtain ⟨c', R', d, S, q, sub, se⟩ := e
  obtain ⟨rfl, rfl⟩ := pred_unique I he p q
  exact ⟨d, S, sub, se⟩

include zf

/-- Pull an arbitrary internally finite sequence and one base point
back to a single stage of the directed system. -/
theorem directed_tuple (hw : M.IsOmega ω) (dir : DirectedFamily M D)
    (un : M.IsUnionOf X D) {u n s : M.Domain} (hu : M.mem u X)
    (hn : M.mem n ω) (fn : M.IsSetFunctionFromTo I s n X) :
    ∃ Y, M.mem Y D ∧ M.mem u Y ∧ M.IsSetFunctionFromTo I s n Y := by
  let P := fun b => ∃ Y, M.mem Y D ∧ M.mem u Y ∧
      ∀ i, M.mem i b → ∀ y, M.PairMember I i y s → M.mem y Y
  have ind : ∀ b, M.mem b ω → P b := by
    apply hw.induction P
    · obtainₛ E, hE := ⟪b ∈ ω | ∃ Y ∈ D, u ∈ Y ∧ ∀ i ∈ b,
        ∀ y, Formula.satisfies_orderedPairMem_iff(i, y, s) → y ∈ Y⟫ using I
      exact ⟨E, hE⟩
    · intro o ho
      obtain ⟨Y, hy, uy⟩ := (un u).mp hu
      exact ⟨Y, hy, uy, fun i hi => (ho i hi).elim⟩
    · rintro b _ ⟨Y, hy, uy, prev⟩ t succ
      have step : ∃ Z, M.mem Z D ∧ Sub M Y Z ∧
          ∀ y, M.PairMember I b y s → M.mem y Z := by
        by_cases hit : ∃ y, M.PairMember I b y s
        · obtain ⟨y, h⟩ := hit
          obtain ⟨T, ht, yt⟩ := (un y).mp (fn.output_mem_of_pairMember h)
          obtain ⟨Z, hz, yz, tz⟩ := dir.2 Y T hy ht
          exact ⟨Z, hz, yz, fun y' h' => fn.1.2 b y y' h h' ▸ tz y yt⟩
        · exact ⟨Y, hy, fun _ h => h, fun y h => (hit ⟨y, h⟩).elim⟩
      obtain ⟨Z, hz, yz, last⟩ := step
      refine ⟨Z, hz, yz u uy, fun i hi y h => ?_⟩
      rcases (succ i).mp hi with hb | hb
      · exact yz y (prev i hb y h)
      · have ib := zf.1.eq_of_same_members i b hb
        exact last y (ib ▸ h)
  obtain ⟨Y, hy, uy, h⟩ := ind n hn
  refine ⟨Y, hy, uy, fn.1, fn.2.1, fun i hi => ?_⟩
  obtain ⟨y, _, iy⟩ := fn.2.2 i hi
  exact ⟨y, h i hi y iy, iy⟩

theorem InternalElem.directedUnion (hw : M.IsOmega ω) (dir : DirectedFamily M D)
    (un : M.IsUnionOf X D) (el : ∀ Y, M.mem Y D → InternalElem I ω A W Y) :
    InternalElem I ω A W X := by
  obtain ⟨Y, hy⟩ := dir.1
  obtain ⟨c, R, _, _, pred, sy, _⟩ := el Y hy
  obtain ⟨u, uy⟩ := sy.target.2.1
  have hu := (un u).mpr ⟨Y, hy, uy⟩
  have sub : M.MemberSubset X A := by
    intro x hx
    obtain ⟨Z, hz, xz⟩ := (un x).mp hx
    obtain ⟨_, _, sz, _⟩ := (el Z hz).fixed I zf.1 pred
    exact sz.subset x xz
  obtain ⟨C, code⟩ := scode_exists_l I zf hw
  have sk : Ssk_closed_d I ω c A u C X := by
    rintro a i n s ha hi hn hs ⟨x, hx, wit⟩
    obtain ⟨Z, hz, uz, fn⟩ := directed_tuple I zf hw dir un hu hn hs
    obtain ⟨_, _, sz, ez⟩ := (el Z hz).fixed I zf.1 pred
    obtain ⟨f, fill, ff⟩ := senv_fill_exists_l I zf (ω := ω) fn uz
    obtain ⟨g, upd, _⟩ := senv_update_exists_l I zf (ff.mono_target_l I sz.subset) hi hx
    have val := (ssk_wit_decode_l I zf.1 hn (hs.mono_target_l I sub) fill upd).mp wit
    obtain ⟨y, q, yz, update, sat⟩ :=
      stv_of_selem_l I zf hw sz code ez a i f ha hi ff ⟨x, g, hx, upd, val⟩
    exact ⟨y, (un y).mpr ⟨Z, hz, yz⟩, n, f, q, hn, hs.mono_target_l I sub, fill, update, sat⟩
  obtain ⟨d, S, sx, ex⟩ := selem_of_skolem_l I zf hw pred.1 code sub hu sk
  exact ⟨c, R, d, S, pred, sx, ex⟩

theorem InternalCond.directedUnion (hw : M.IsOmega ω) (dir : DirectedFamily M D)
    (un : M.IsUnionOf X D) {k : Kind} {names : List M.Domain}
    (ok : ∀ Y, M.mem Y D → InternalCond I k ω δ A W names Y) (size : Small I k ω δ X) :
    InternalCond I k ω δ A W names X := by
  obtain ⟨Y, hy⟩ := dir.1
  exact ⟨InternalElem.directedUnion I zf hw dir un (fun Z hz => (ok Z hz).1),
    fun x hx => (un x).mpr ⟨Y, hy, (ok Y hy).2.1 x hx⟩, size⟩

end UltimateL.Prelim
