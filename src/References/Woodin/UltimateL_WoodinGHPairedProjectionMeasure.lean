import UltimateL_WoodinGHProjectionVote

/-! Two arbitrary ordinal projections at the same first failed union. Their
alphabets and trees need not agree. In the non-cover case one OD nonprincipal
measure works for both signs, for every pair and every short internal list
of test reals. The two genuine presentations live at the same prefix.
Agreement is not asserted simultaneously on *all* reals. The test list is an
internal Fn0_d l R g with l < κ. The output measure is countably complete,
not claimed κ-complete: the short-list conclusion uses the internal rank
bound gh_exit_short_bound, followed by a final segment. External countability
of a reflected model does not supply an internal list of all its reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (ord : M.IsOrdinal κ)
    (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include real ad dc th ord early bad in
private theorem gh_short_tests_on_ordinal_tail {A W l g V : M.Domain}
    (ultra : Maximal_d (ℳ := M) κ V) (tails : GhFinalSegments (M := M) κ V)
    (rows : ∀ i, M.mem i κ → ∀ Y, GhIndexCell (M := M) R W i Y → GhPresented Z w R θ Y)
    (un : GhIndexUnion (M := M) R W κ A) (lk : M.mem l κ) (fn : Fn0_d l R g) :
    ∃ B, M.mem B V ∧ ∀ j, M.mem j B → ∃ Y, GhIndexUnion (M := M) R W j Y ∧
      GhPresented Z w R θ Y ∧ M.MemberSubset Y A ∧
      ∀ t x, Rd_entry_d t x g → (M.mem x Y ↔ M.mem x A) := by
  have wk := gh_exit_uncountable Z real ad dc th ord bad
  obtain ⟨h,hf,keep⟩ := gh_indices_for_tests Z ord wk un fn
  obtain ⟨b,bk,bd⟩ := gh_exit_short_bound Z real ad dc th ord early bad lk hf
  obtain ⟨B,bv,tail⟩ := tails b bk
  refine ⟨B,bv,?_⟩
  intro j jb
  have jk := ultra.1.1 B bv j jb
  obtain ⟨Y,y⟩ := gh_index_union Z R W j
  have sub : M.MemberSubset Y A := by
    intro x xy
    obtain ⟨xr,i,ij,ix⟩ := (y x).mp xy
    exact (un x).mpr ⟨xr,i,ord.transitive j jk i ij,ix⟩
  refine ⟨Y,y,early j jk W (fun i ij => rows i (ord.transitive j jk i ij)) Y y,sub,?_⟩
  intro t x tx
  refine ⟨sub x,?_⟩
  intro xa
  obtain ⟨tl,xr⟩ := fn.bound_l tx
  obtain ⟨i,_,ti⟩ := hf.2.2 t tl
  exact (y x).mpr ⟨xr,i,(ord.mem jk).transitive b (tail j jb) i (bd t i ti),keep t i x ti tx xa⟩

/-- A single, pair-independent measure with paired signed prefix presentations. -/
def GhPairedProjectionMeasure (w R θ κ : M.Domain) : Prop :=
    ∃ V, Maximal_d (ℳ := M) κ V ∧ FilterZF.Cc_d w κ V ∧ Ed_nonprincipal_d (M := M) V ∧
      Od_d V ∧ GhFinalSegments (M := M) κ V ∧
      ∀ P Q E N, M.IsOrdinal P → M.IsOrdinal Q → M.MemberSubset E R → Cm_d R E N →
        GhOrdinaryProjection Z w P E → GhOrdinaryProjection Z w Q N →
        ∃ W W', GhIndexUnion (M := M) R W κ E ∧ GhIndexUnion (M := M) R W' κ N ∧
          ∀ l g, M.mem l κ → Fn0_d l R g → ∃ B, M.mem B V ∧ ∀ j, M.mem j B →
            ∃ Y D, GhIndexUnion (M := M) R W j Y ∧ GhIndexUnion (M := M) R W' j D ∧
              GhPresented Z w R θ Y ∧ GhPresented Z w R θ D ∧
              M.MemberSubset Y E ∧ M.MemberSubset D N ∧
              (∀ x, M.mem x Y → ¬ M.mem x D) ∧
              ∀ t x, Rd_entry_d t x g →
                ((M.mem x Y ↔ M.mem x E) ∧ (M.mem x D ↔ ¬ M.mem x E))

include real ad dc th ord early bad in
set_option maxHeartbeats 1600000 in
theorem gh_paired_projection_measure (nc : ¬ GhMeasureCover Z w R κ) :
    GhPairedProjectionMeasure Z w R θ κ := by
  have wk := gh_exit_uncountable Z real ad dc th ord bad
  obtain ⟨V,ul,cc,ov,tail⟩ := gh_martin_at_exit Z real ad dc th ord early bad wk
  refine ⟨V,ul,cc,gh_tail_nonprincipal Z ul tail,ov,tail,?_⟩
  intro P Q E N op oq er cm pr qr
  obtain ⟨W,rows,un⟩ := gh_levels_of_any_projection Z real ad dc th ord early bad op er pr nc
  have nr : M.MemberSubset N R := fun x xn => ((cm x).mp xn).1
  obtain ⟨W',rows',un'⟩ := gh_levels_of_any_projection Z real ad dc th ord early bad oq nr qr nc
  refine ⟨W,W',un,un',?_⟩
  intro l g lk fn
  obtain ⟨B,bv,pos⟩ := gh_short_tests_on_ordinal_tail Z real ad dc th ord early bad ul tail rows un lk fn
  obtain ⟨C,cv,neg⟩ := gh_short_tests_on_ordinal_tail Z real ad dc th ord early bad ul tail rows' un' lk fn
  obtain ⟨H,hv,hb,hc⟩ := ul.1.2.2.2 B C bv cv
  refine ⟨H,hv,?_⟩
  intro j jh
  obtain ⟨Y,y,py,ye,yes⟩ := pos j (hb j jh)
  obtain ⟨D,d,pd,dn,no⟩ := neg j (hc j jh)
  refine ⟨Y,D,y,d,py,pd,ye,dn,fun x xy xd => ((cm x).mp (dn x xd)).2 (ye x xy),?_⟩
  intro t x tx
  exact ⟨yes t x tx,(no t x tx).trans ((cm x).trans (and_iff_right (fn.bound_l tx).2))⟩

/- Exact obstructions to the small-Martin step for the actual two trees.
A real measure cover at the first exit can obstruct only when the exit is
strictly below *both* alphabets. In its absence both signs have the
simultaneous strong local approximation above. -/
include real ad dc th in
set_option maxHeartbeats 1600000 in
theorem gh_dual_projection_obstruction {P Q E N : M.Domain}
    (op : M.IsOrdinal P) (oq : M.IsOrdinal Q) (er : M.MemberSubset E R)
    (cm : Cm_d R E N) (pr : GhOrdinaryProjection Z w P E) (qr : GhOrdinaryProjection Z w Q N)
    (no : ¬ GhRawHom Z w θ E) :
    ∃ κ, M.mem κ θ ∧ M.MemberSubset κ P ∧ M.MemberSubset κ Q ∧
      (¬ GhUnionClosed Z w R θ κ) ∧ (∀ i, M.mem i κ → GhUnionClosed Z w R θ i) ∧
      ((M.mem κ P ∧ M.mem κ Q ∧ GhMeasureCover Z w R κ) ∨
        (¬ GhMeasureCover Z w R κ ∧ GhPairedProjectionMeasure Z w R θ κ)) := by
  have miss : ¬ GhPresented Z w R θ E := fun p => no (gh_denormalize Z real ad dc th p)
  have nr : M.MemberSubset N R := fun x h => ((cm x).mp h).1
  have dual : ∀ x, M.mem x E ↔ M.mem x R ∧ ¬ M.mem x N := by
    intro x
    refine ⟨fun xe => ⟨er _ xe,fun xn => ((cm x).mp xn).2 xe⟩,?_⟩
    exact fun ⟨xr,n⟩ => Classical.byContradiction fun h => n ((cm x).mpr ⟨xr,h⟩)
  have missN : ¬ GhPresented Z w R θ N := fun p => miss (gh_plain_complement Z real ad dc th p dual).1
  obtain ⟨κ,kt,kp,fail,sm⟩ := gh_exit_of_projection Z real ad dc th op er pr miss
  obtain ⟨ν,lt,lq,fail',sm'⟩ := gh_exit_of_projection Z real ad dc th oq nr qr missN
  have eq : κ = ν := by
    rcases KP.ordinal_trichotomy_l K (th.1.mem kt) (th.1.mem lt) with h|h|h
    · exact h
    · exact (fail (sm' κ h)).elim
    · exact (fail' (sm ν h)).elim
  subst ν
  refine ⟨κ,kt,kp,lq,fail,sm,?_⟩
  by_cases covered : GhMeasureCover Z w R κ
  · have strict {p A : M.Domain} (ordP : M.IsOrdinal p) (sub : M.MemberSubset κ p)
        (ar : M.MemberSubset A R) (t : GhOrdinaryProjection Z w p A) (u : ¬ GhPresented Z w R θ A) :
        M.mem κ p := by
      rcases KP.ordinal_trichotomy_l K (th.1.mem kt) ordP with eq|kp|pk
      · subst p
        obtain ⟨_,_,_,pair,space,tree,read⟩ := t
        exact (u (gh_wilson_tree Z dc real ad th kt pair space covered ar tree read)).elim
      · exact kp
      exact (KP.mem_irrefl_d K _ (sub p pk)).elim
    exact .inl ⟨strict op kp er pr miss,strict oq lq nr qr missN,covered⟩
  exact .inr ⟨covered,gh_paired_projection_measure Z real ad dc th (th.1.mem kt) sm fail covered⟩

#print axioms gh_dual_projection_obstruction
#print axioms gh_paired_projection_measure
end UltimateL.Intro.RankMarker
