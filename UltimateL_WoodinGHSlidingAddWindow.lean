import UltimateL_WoodinGHSlidingAllWindows
import UltimateL_WoodinGHSlidingRelation
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! A bounded addition test on a fixed ordinal window. Only the
interval and its exact ordinal rank map are witnesses. They live in a
common actual Jensen bound; the final trace is not an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z

/-- The interval [a,d) has the exact ordinal rank i, with both its
carrier and its graph bounded by D. The check a⊆d also covers i=0. -/
set_predicate GhSlideAdd / ghSlideAdd_m (D d a i) in M :=
  ⟪a ⊆ d ∧ ∃ X ∈ D, ∃ F ∈ D, X ⊆ d ∧ (∀ x ∈ d, x ∈ X ↔ x ∉ a) ∧
    Fn0_d(X,i,F) ∧ (∀ j ∈ i, ∃ x ∈ X, rd_entry0_sat_l(x,j,F)) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ∈ y ↔ GhRankLt(i,F,x,y)⟫

private theorem gh_slide_add_rank_delta {n} (i F x y : Term n) :
    (ghRankLt_m i F x y).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

theorem gh_slide_add_delta {n} (D d a i : Term n) : (ghSlideAdd_m D d a i).IsDelta0 := by
  refine .conj (.atom ..) (.existsMem _ (.existsMem _ (.conj (.atom ..) (.conj ?_ ?_))))
  · exact .forallMem _ (.iff (.mem ..) (.neg (.mem ..)))
  · exact .conj (fn0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
        (.forallMem _ (.forallMem _ (.iff (.mem ..) (gh_slide_add_rank_delta ..)))))

variable {a d i X W F : M.Domain}

include Z in
set_option maxHeartbeats 1100000 in
/-- Ambient ordinal addition gives the genuine inverse index map on
its tail. Pointwise readings are the existing ordinal-addition laws. -/
private theorem gh_slide_tail_rank (oa : M.IsOrdinal a) (oi : M.IsOrdinal i)
    (cut : ∀ x, M.mem x X ↔ M.mem x d ∧ ¬ M.mem x a)
    (sum : M.IsOrdinalAddition J d a i) :
    ∃ F, M.IsSetFunctionFromTo J F X i ∧ M.IsSetSurjectiveOnto J F X i ∧
      ∀ x y, M.mem x X → M.mem y X → (M.mem x y ↔ GhRankLt i F x y) := by
  obtainₛ (point) F,fn,read := ⟪x ∈ X ↦ j ∈ i | ordAdd(x,a,j)⟫ using J
  case value =>
    intro x xx
    obtain ⟨xd,xa⟩ := (cut x).mp xx
    rcases (ZF.ordinalAddition_mem_iff Z J oi sum).mp xd with m|⟨j,ji,hj⟩
    · exact (xa m).elim
    · exact ⟨j,ji,hj,fun k hk => ZF.ordinalAddition_right_injective Z J oa (oi.mem ji)
        hk.right_isOrdinal hj hk⟩
  refine ⟨F,fn,?_,?_⟩
  · intro j ji
    obtain ⟨x,add,_⟩ := ZF.ordinalAddition_existsUnique Z J a (oi.mem ji)
    have xd := (ZF.ordinalAddition_mem_iff Z J oi sum).mpr (.inr ⟨j,ji,add⟩)
    have xa : ¬ M.mem x a := fun xa =>
      KP.mem_irrefl_d K x (ZF.ordinalAddition_left_member_mem_value Z J oa (oi.mem ji) xa add)
    have xx := (cut x).mpr ⟨xd,xa⟩
    exact ⟨x,xx,(read x j).mpr ⟨xx,add⟩⟩
  · intro x y xx yx
    have law j k (ji : M.mem j i) (ki : M.mem k i)
        (xj : Rd_entry_d x j F) (yk : Rd_entry_d y k F) :
        M.mem x y ↔ M.mem j k :=
      ZF.ordinalAddition_values_mem_iff Z J oa (oi.mem ji) (oi.mem ki)
        ((read x j).mp xj).2 ((read y k).mp yk).2
    constructor
    · intro xy
      obtain ⟨j,ji,xj⟩ := fn.2.2 x xx
      obtain ⟨k,ki,yk⟩ := fn.2.2 y yx
      exact ⟨j,ji,xj,k,ki,yk,(law j k ji ki xj yk).mp xy⟩
    · rintro ⟨j,ji,xj,k,ki,yk,jk⟩
      exact (law j k ji ki xj yk).mpr jk

include Z in
private theorem gh_slide_tail_collapse (oi : M.IsOrdinal i)
    (edges : ∀ x y, Rd_entry_d x y W ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (fn : Fn0_d X i F) (onto : M.IsSetSurjectiveOnto J F X i)
    (rnk : ∀ x y, M.mem x X → M.mem y X → (M.mem x y ↔ GhRankLt i F x y)) :
    Wc_map_d X W i F := by
  refine ⟨oi.transitive,fn,onto,?_⟩
  intro x xx u ui xu v vi
  constructor
  · intro vu
    obtain ⟨y,yx,yv⟩ := onto v vi
    have yx' := (rnk y x yx xx).mpr ⟨v,vi,yv,u,ui,xu,vu⟩
    exact ⟨y,yx,(edges y x).mpr ⟨yx,xx,yx'⟩,yv⟩
  · rintro ⟨y,yx,yx',yv⟩
    obtain ⟨j,_,yj,k,_,xk,jk⟩ := (rnk y x yx xx).mp ((edges y x).mp yx').2.2
    have f := fn0_function_l K fn
    exact (f.1.2 y j v yj yv) ▸ (f.1.2 x k u xk xu) ▸ jk

include Z in
private theorem gh_slide_tail_sound (oa : M.IsOrdinal a) (od : M.IsOrdinal d)
    (oi : M.IsOrdinal i) (sub : M.MemberSubset a d)
    (cut : ∀ x, M.mem x X ↔ M.mem x d ∧ ¬ M.mem x a)
    (edges : ∀ x y, Rd_entry_d x y W ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (fn : Fn0_d X i F) (onto : M.IsSetSurjectiveOnto J F X i)
    (rnk : ∀ x y, M.mem x X → M.mem y X → (M.mem x y ↔ GhRankLt i F x y)) :
    M.IsOrdinalAddition J d a i := by
  have rem : ∃ j, M.IsOrdinalAddition J d a j := by
    rcases KP.ordinal_trichotomy_l K oa od with eq|lt|gt
    · obtain ⟨e,empty⟩ := KP.exists_empty K
      exact ⟨e,(ZF.ordinalAddition_zero_iff Z J empty).mpr eq.symm⟩
    · obtain ⟨j,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J oa od lt
      exact ⟨j,add⟩
    · exact (KP.mem_irrefl_d K d (sub d gt)).elim
  obtain ⟨j,add⟩ := rem
  have oj := add.right_isOrdinal
  obtain ⟨G,gf,go,gr⟩ := gh_slide_tail_rank Z oa oj cut add
  have A := gh_slide_tail_collapse Z oi edges fn onto rnk
  have B := gh_slide_tail_collapse Z oj edges (fn0_of_function_l K gf) go gr
  have same := A.unique_l Z B
  exact same.symm ▸ add

include Z in
set_option maxHeartbeats 1450000 in
/-- For all endpoints below h and all right arguments ≤ ζ, one
actual element of U bounds an exact Δ₀ check of ordinal addition. -/
theorem gh_sliding_add_window {S β U h ζ : M.Domain}
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (height : ∀ j, M.mem j β ↔ M.mem j U ∧ M.IsOrdinal j)
    (cross : LimitCrossValues_d β U) (hb : M.mem h β) (zb : M.mem ζ β) :
    ∃ D, M.mem D U ∧ ∀ a d i, M.mem a h → M.mem d h → M.MemberSubset i ζ → M.IsOrdinal i →
      (GhSlideAdd D d a i ↔ M.IsOrdinalAddition J d a i) := by
  obtain ⟨c,Q,cb,hc,lc,jc,_⟩ := gh_sliding_upper Z tr lim lev height cross hb [] (by simp)
  obtain ⟨s,ss⟩ := KP.exists_successor K ζ
  have sb := Pmax.Prep.succ_mem_limit_l Z lim zb ss
  obtain ⟨H,B,Hb,_,_,jb,save⟩ := gh_sliding_all_windows Z tr lim lev height cross sb cb jc
  have qU := ja_mem_l S K₁ cb jc.2 lev.2
  have bU := ja_mem_l S K₁ Hb jb.2 lev.2
  obtain ⟨D,dU,box⟩ := (plain_jensen_limit_rud Z lim lev).union_l K qU bU
  refine ⟨D,dU,?_⟩
  intro a d i ah dh iz oi
  have oh := lim.1.mem hb
  have oa := oh.mem ah
  have od := oh.mem dh
  have aQ := ja_ordinal_subset_l K₁ tr lc.1 jc.2 a (lc.1.transitive h hc a ah)
  have dQ := ja_ordinal_subset_l K₁ tr lc.1 jc.2 d (lc.1.transitive h hc d dh)
  obtain ⟨X,xQ,cut⟩ := (plain_jensen_limit_rud Z lc jc).exists_l K .diff dQ aQ dQ
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ .mem (.bound 1) .newest
    delta0 := deltaₛ .mem .. }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a⟩
  obtain ⟨W,wQ,read⟩ := gh_sliding_relation Z lc tr jc φ ρ xQ xQ (fun j => j.elim0)
  have edges x y : Rd_entry_d x y W ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y := by
    rw [read]
    simp only [schema_eval,φ,Formula.satisfies_mem_iff]
    rfl
  have is : M.mem i s := by
    apply (ss i).mpr
    rcases KP.ordinal_trichotomy_l K oi (lim.1.mem zb) with eq|lt|gt
    · exact .inr (eq ▸ fun _ => Iff.rfl)
    · exact .inl lt
    · exact (KP.mem_irrefl_d K ζ (iz ζ gt)).elim
  constructor
  · rintro ⟨sub,Y,_,G,_,yd,rule,fn,onto,rnk⟩
    have eq : Y = X := Z.1.eq_of_same_members Y X (fun t => (show M.mem t Y ↔ _ from
      ⟨fun ty => ⟨yd t ty,(rule t (yd t ty)).mp ty⟩,fun ⟨td,ta⟩ => (rule t td).mpr ta⟩).trans (cut t).symm)
    subst Y
    exact gh_slide_tail_sound Z oa od oi sub cut edges fn onto (fun x y xx yx => rnk x xx y yx)
  · intro add
    obtain ⟨F,fn,onto,rnk⟩ := gh_slide_tail_rank Z oa oi cut add
    have cmp x y (xx : M.mem x X) (yx : M.mem y X) :
        Rd_entry_d x y W ↔ GhRankLt i F x y :=
      (edges x y).trans ((and_iff_right xx).trans ((and_iff_right yx).trans (rnk x y xx yx)))
    have fB := save X xQ i F W is fn onto wQ cmp
    exact ⟨fun t ta => (ZF.ordinalAddition_mem_iff Z J oi add).mpr (.inl ta),
      X,(box X).mpr (.inl xQ),F,(box F).mpr (.inr fB),
      (fun t tx => ((cut t).mp tx).1),
      (fun t td => (cut t).trans (and_iff_right td)),
      fn0_of_function_l K fn,onto,fun x xx y yx => rnk x y xx yx⟩

#print axioms gh_slide_add_delta
#print axioms gh_sliding_add_window
end UltimateL.Intro.RankMarker
