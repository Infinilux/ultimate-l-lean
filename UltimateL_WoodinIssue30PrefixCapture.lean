import UltimateL_WoodinIssue30GuardBook
/-!
# Steel 6.7: no missed task can reappear below a protected height

Freezing only individual old witnesses would not suffice: the ordinal
and the entire predense subset, not just its members, have to remain
in the old hull as well.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


set_predicate Lock / lock_m (X Y δ) in M using I, Z.1 :=
  ⟪∀ V, v_sat_l(δ,V) → ∀ z, z ⊆ V → (z ∈ Y ↔ z ∈ X)⟫

set_predicate Done / done_m (w A X δ) in M using C, Z.1 :=
  ⟪∀ ε ∈ A, ε ∈ X → (ε ∈ δ ∨ Formula.satisfies_extensionalEq_iff_eq(ε,δ)) →
    Catches(w,X,ε)⟫

set_predicate Ready / ready_m (w A X) in M using C :=
  ⟪∀ δ ∈ A, δ ∈ X → Catches(w,X,δ)⟫

variable {C}

theorem Lock.lower (guard : Lock C X Y δ) (ed : M.mem ε δ) (hd : M.IsOrdinal δ) :
    Lock C X Y ε := by
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z hd
  intro W ew z sz
  exact guard V rank z (fun x hx =>
    v_transitive_l I rank W (ZF.v_mem_l I Z ew rank ed) x (sz x hx))

theorem Lock.index (guard : Lock C X Y ε) (he : M.IsOrdinal ε) :
    M.mem ε Y ↔ M.mem ε X := by
  obtain ⟨V,hv⟩ := ZF.v_exists_l I Z he
  exact guard V hv ε (ZF.v_ordinal_subset_l I Z hv)

theorem Lock.save (guard : Lock C X Y δ) (xy : M.MemberSubset X Y)
    (done : Catches C w X δ) : Catches C w Y δ := by
  intro V rank D dy sub pred
  obtain ⟨b,hbD,hbX,t,ht,hit⟩ := done V rank D ((guard V rank D sub).mp dy) sub pred
  have vt := v_transitive_l I rank
  refine ⟨b,hbD,xy b hbX,t,ht,fun x hx => xy x (hit.1 x hx),hit.2.1,?_⟩
  intro z hz x hx hxY
  have low := vt z (vt b (sub b hbD) z hz) x hx
  exact hit.2.2 z hz x hx ((guard V rank x (vt x low)).mp hxY)

theorem Lock.save_done (guard : Lock C X Y δ) (hd : M.IsOrdinal δ) (xy : M.MemberSubset X Y)
    (done : Done C w A X δ) : Done C w A Y δ := by
  rintro ε ea ey (ed|rfl)
  · have keep := guard.lower ed hd
    exact keep.save xy (done ε ea ((keep.index (hd.mem ed)).mp ey) (.inl ed))
  · exact guard.save xy (done _ ea ((guard.index hd).mp ey) (.inr rfl))

theorem first_miss (bad : ¬ Ready C w A X) :
    ∃ δ, M.mem δ A ∧ M.mem δ X ∧ ¬ Catches C w X δ ∧
      ∀ ε, M.mem ε A → M.mem ε X → M.mem ε δ → Catches C w X ε := by
  obtainₛ B, spec := ⟪δ ∈ A | δ ∈ X ∧ ¬ Catches(w,X,δ)⟫ using I
  have ne : ∃ δ, M.mem δ B := by
    apply Classical.byContradiction
    intro no
    exact bad (fun δ ha hx => Classical.byContradiction fun miss => no ⟨δ,(spec δ).mpr ⟨ha,hx,miss⟩⟩)
  obtain ⟨δ,hδ,minimal⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨da,dx,fail⟩ := (spec δ).mp hδ
  exact ⟨δ,da,dx,fail,fun ε ea ex ed => Classical.byContradiction fun no =>
    minimal ε ((spec ε).mpr ⟨ea,ex,no⟩) ed⟩

#print axioms Lock.save_done
theorem Book.repair (a : Heights C w A U Λ)
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (high : M.mem w χ)
    (her : H_d I χ H) (book : Book C w A U T G)
    (hX : Bh_elem_d I w H X) (count : M.CardinalLessOrEqual I X w)
    (wx : M.mem w X) (tx : M.mem T X) (gx : M.mem G X) (bad : ¬ Ready C w A X) :
    ∃ δ Y, M.mem δ A ∧ M.mem δ X ∧ ¬ Catches C w X δ ∧
      Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
      (∀ z, M.mem z U → (M.mem z Y ↔ M.mem z X)) ∧
      (∀ ε, M.mem ε A → M.mem ε δ → Lock C X Y ε) ∧ Done C w A Y δ := by
  obtain ⟨δ,da,dx,miss,before⟩ := first_miss bad
  obtain ⟨Y,el,cy,xy,keep,lock,cap⟩ := book.advance hw reg high her hX count wx tx gx dx da
  refine ⟨δ,Y,da,dx,miss,el,cy,xy,keep,lock,?_⟩
  rintro ε ea ey (ed|rfl)
  · have guard : Lock C X Y ε := lock ε ea ed
    exact guard.save xy (before ε ea ((guard.index (a.ord.mem (a.sub ε ea))).mp ey) ed)
  · exact cap

#print axioms Book.repair
end UltimateL.Intro.WeakCollapse.Steel67
