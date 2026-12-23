import UltimateL_WoodinGHThinOrdinalErase

/-! Using the internally coded ordinal-indexed countable-union theorem, a
single small section at a countable ordinal suffices, even if the ordinal is
not hereditarily countable inside HOD. The union theorem is an explicit
hypothesis here, not a new axiom. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R e q x D : M.Domain} (real : Baire_d J w R) (ψ : Kh_form_m 2)

noncomputable def ghOrdCell_m {d} (w e y q : Term d) : Formula 1 d :=
  (ghThinOrdCell ψ).native_l (fun i => [y,q,w].get i) w e
theorem ghOrdCell_m_freeClosed {d} (w e y q : Term d) (hw : w.freeSupport = [])
    (he : e.freeSupport = []) (hy : y.freeSupport = []) (hq : q.freeSupport = []) :
    (ghOrdCell_m ψ w e y q).FreeClosed :=
  (ghThinOrdCell ψ).native_closed_l _ w e
    (Fin.cases hy (Fin.cases hq (Fin.cases hw (fun i => i.elim0)))) hw he

def GhOrdCellRaw (w e y q : M.Domain) : Prop :=
  Kh_truth_d e (Kh_counted_d w) (ghThinOrdCell ψ) (fun i => [y,q,w].get i)

theorem ghOrdCell_sat_l (ext : Extensional M) {d} (ρ : Env M d) (w e y q : Term d) :
    Formula.satisfies ρ (ghOrdCell_m ψ w e y q) ↔
      GhOrdCellRaw (M:=M) ψ (w.eval ρ) (e.eval ρ) (y.eval ρ) (q.eval ρ) := by
  refine (gh_hc_language_read ext (ghThinOrdCell ψ) ρ (fun i => [y,q,w].get i) w e).trans ?_
  exact Iff.of_eq (congrArg (Kh_truth_d (e.eval ρ) (Kh_counted_d (w.eval ρ)) (ghThinOrdCell ψ))
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))

attribute [local simp] ghOrdCell_m_freeClosed

/-- Internal statement of the countable-union principle for an ordinal-indexed
relation on Baire reals. No sequence of enumerations or external class-function
on the ambient model is presupposed. -/
def GhOrdinalCountableUnion (w R : M.Domain) : Prop :=
  ∀ κ F E, M.IsHartogsNumber J κ w → M.IsSetFunction J F →
    (∀ q, M.mem q κ → ∃ S, M.PairMember J q S F) →
    (∀ q S, M.mem q κ → M.PairMember J q S F → M.MemberSubset S R ∧ M.CardinalLessOrEqual J S w) →
    (∀ y, M.mem y E ↔ ∃ q S, M.mem q κ ∧ M.PairMember J q S F ∧ M.mem y S) →
    M.CardinalLessOrEqual J E w

include real in
set_option maxHeartbeats 3300000 in
theorem gh_thin_erased_small (un : GhOrdinalCountableUnion Z w R)
    (read : ∀ y, M.mem y D ↔ GhThinRead (M:=M) (ghThinOrdErase ψ) w R e w y) :
    M.CardinalLessOrEqual J D w := by
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtainₛ (point) F,fn,fr := ⟪q ∈ κ ↦ S ∈ P | ∀ y, y ∈ S ↔
    y ∈ R ∧ ghOrdCell_sat_l[ψ] (w,e,y,q)⟫ using J
  case value =>
    intro q _
    obtainₛ A,spec := ⟪y ∈ R | ghOrdCell_sat_l[ψ] (w,e,y,q)⟫
    exact ⟨A,(pow A).mpr (fun y ya => ((spec y).mp ya).1),spec,
      fun B law => Z.1.eq_of_same_members _ _ (fun y => (spec y).trans (law y).symm)⟩
  have count {q} (qk : M.mem q κ) : Kh_counted_d w q :=
    gh_counted_subset Z real.1 (hart.1.mem qk).transitive ((hart.2 q (hart.1.mem qk)).mp qk) (fun _ => id)
  have cells {q S} (qk : M.mem q κ) (row : M.PairMember J q S F) (y) :
      M.mem y S ↔ M.mem y R ∧ GhCappedCell (M:=M) ψ w R e q y :=
    (((fr q S).mp row).2 y).trans (and_congr_right (fun _ => gh_thin_ord_cell Z real ψ (count qk)))
  have indexed q (qk : M.mem q κ) : ∃ S, M.PairMember J q S F := by
    exact (fn.2.1 q).mp qk
  apply un κ F D hart fn.1 indexed
  · intro q S qk row
    refine ⟨fun y ys => ((cells qk row y).mp ys).1,?_⟩
    by_cases nonempty : ∃ y, M.mem y S
    · obtain ⟨y,ys⟩ := nonempty
      obtain ⟨_,A,ah,_,law⟩ := (cells qk row y).mp ys
      have sub : M.MemberSubset S A := by
        intro z zs
        obtain ⟨_,B,_,zb,law'⟩ := (cells qk row z).mp zs
        exact (law z).mpr ((law' z).mp zb)
      obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J sub
      obtain ⟨_,inj⟩ := gh_thin_small Z real.1 ah
      exact ZF.exists_compositionInjection Z J incl inj
    exact ZF.exists_inclusionInjection Z J (show M.MemberSubset S w from
      fun y ys => (nonempty ⟨y,ys⟩).elim)
  intro y
  constructor
  · intro yd
    obtain ⟨yr,yt⟩ := (read y).mp yd
    have yh := (gh_counted_omega_reals Z real.1).2 y (fn0_of_function_l K ((real.2 y).mp yr))
    obtain ⟨q,oq,qh,cell⟩ := (gh_thin_ord_erase Z real ψ yh).mp yt
    have qk := (hart.2 q oq).mpr (gh_thin_small Z real.1 qh)
    obtain ⟨S,qS⟩ := indexed q qk
    exact ⟨q,S,qk,qS,(cells qk qS y).mpr ⟨yr,cell⟩⟩
  rintro ⟨q,S,qk,row,ys⟩
  obtain ⟨yr,cell⟩ := (cells qk row y).mp ys
  have yh := (gh_counted_omega_reals Z real.1).2 y (fn0_of_function_l K ((real.2 y).mp yr))
  exact (read y).mpr ⟨yr,(gh_thin_ord_erase Z real ψ yh).mpr ⟨q,hart.1.mem qk,count qk,cell⟩⟩

include real in
theorem gh_thin_wide_no_ordinal_cap (un : GhOrdinalCountableUnion Z w R)
    (wide : GhThinWide Z w R x) (empty : ∀ a, ¬M.mem a e)
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (hit : GhThinRead (M:=M) ψ w R e q x) (small : M.CardinalLessOrEqual J D w)
    (cover : ∀ y, GhThinRead (M:=M) ψ w R e q y → M.mem y D) : False := by
  obtain ⟨A,law⟩ := gh_thin_set Z ψ (w:=w) (r:=R) (e:=e) (c:=q)
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J (show M.MemberSubset A D from
    fun y ya => cover y ((law y).mp ya))
  obtain ⟨_,inj⟩ := small
  have ah := gh_thin_count Z real (D:=A) (fun y ya => ((law y).mp ya).1)
    (ZF.exists_compositionInjection Z J incl inj)
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp hit.1))
  obtain ⟨E,es⟩ := gh_thin_set Z (ghThinOrdErase ψ) (w:=w) (r:=R) (e:=e) (c:=w)
  have eh := gh_thin_erased_small Z real ψ un es
  obtain ⟨y,yes,no⟩ := wide (ghThinOrdErase ψ) e empty
    ⟨hit.1,(gh_thin_ord_erase Z real ψ xh).mpr ⟨q,oq,qh,A,ah,(law x).mpr hit,law⟩⟩ E eh
  exact no ((es y).mpr yes)

#print axioms gh_thin_erased_small
#print axioms gh_thin_wide_no_ordinal_cap
end UltimateL.Intro.RankMarker
