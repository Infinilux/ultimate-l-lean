import UltimateL_WoodinGHSlidingMinimum
import UltimateL_WoodinGHPointInstructions

/-! Exact columns of the original decoder graph, and their true ambient
strict Wadge comparison. No comparison or rank graph is assumed in the
old ready carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_predicate GhNormColumnBit / ghNormColumnBit_m (w R f g E s t) in M :=
  ⟪∃ a ∈ R, ∃ c ∈ R, GhCodePair(w,f,g,t,f,a) ∧ GhCodePair(w,f,g,a,s,c) ∧ c ∈ E⟫

set_predicate GhNormColumnSet / ghNormColumnSet_m (w R f g E s B) in M :=
  ⟪∀ t, t ∈ B ↔ t ∈ R ∧ GhNormColumnBit(w,R,f,g,E,s,t)⟫

/-- The filed original graph, its literal real names and its actual
transitive carrier. Exact Wadge height is a separate property. -/
structure GhNormNativeRow (w R f g E U P F : M.Domain) : Prop where
  wf : Wc_map_d R P U F
  read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
    ∃ c, GhCodePair w f g a b c ∧ M.mem c E
  edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
    (Rd_entry_d a b P ↔ M.mem u v)
  anchor : GhLiteralAnchors (M:=M) w R f g F
  reals : M.mem R U
  rud : Rd_closed_d U

include Z in
theorem gh_norm_column_bit_iff {w R f g E U P F s t v : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (row : GhNormNativeRow (M:=M) w R f g E U P F)
    (sR : M.mem s R) (tR : M.mem t R) (sv : Rd_entry_d s v F) :
    GhNormColumnBit (M:=M) w R f g E s t ↔ M.mem t v := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  constructor
  · rintro ⟨a,ar,c,_,ta,cs,ce⟩
    exact (row.edge a s t v (row.anchor t a tR ta) sv).mp
      ((row.read a s).mpr ⟨ar,sR,c,cs,ce⟩)
  · intro tv
    obtain ⟨a,ta⟩ := gh_codePair_exists Z real.1 idx (rf t tR) idx.fst
    have ar := (real.2 a).mpr (fn0_function_l K ta.1)
    have ps := (row.edge a s t v (row.anchor t a tR ta) sv).mpr tv
    obtain ⟨_,_,c,ac,ce⟩ := (row.read a s).mp ps
    exact ⟨a,ar,c,(real.2 c).mpr (fn0_function_l K ac.1),ta,ac,ce⟩

include Z in
/-- Each actual column is exactly the real intersection of its decoded
set, inside the original carrier. Every old subset of the reals occurs. -/
theorem gh_norm_native_columns {w R f g E U P F : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (row : GhNormNativeRow (M:=M) w R f g E U P F) :
    (∀ s, M.mem s R → ∃ B, M.mem B U ∧ GhNormColumnSet (M:=M) w R f g E s B ∧
      ∀ B', GhNormColumnSet (M:=M) w R f g E s B' → B' = B) ∧
    ∀ B, M.mem B U → M.MemberSubset B R →
      ∃ s, M.mem s R ∧ GhNormColumnSet (M:=M) w R f g E s B := by
  constructor
  · intro s sr
    obtain ⟨v,vu,sv⟩ := row.wf.function.2.1 s sr
    obtain ⟨D,du,rd⟩ := row.rud.exists_l K .diff row.reals vu row.reals
    obtain ⟨B,bu,rb⟩ := row.rud.exists_l K .diff row.reals du row.reals
    have read t : M.mem t B ↔ M.mem t R ∧ M.mem t v := (rb t).trans ⟨fun ⟨h,n⟩ =>
      ⟨h,Classical.byContradiction fun bad => n ((rd t).mpr ⟨h,bad⟩)⟩,
      fun ⟨h,tv⟩ => ⟨h,fun td => ((rd t).mp td).2 tv⟩⟩
    have spec : GhNormColumnSet (M:=M) w R f g E s B := fun t =>
      (read t).trans (and_congr_right fun h => (gh_norm_column_bit_iff Z real idx row sr h sv).symm)
    exact ⟨B,bu,spec,fun B' other => Z.1.eq_of_same_members B' B (fun t => (other t).trans (spec t).symm)⟩
  · intro B bu br
    obtain ⟨s,sr,sB⟩ := row.wf.onto B bu
    exact ⟨s,sr,fun t => ⟨fun h => ⟨br t h,(gh_norm_column_bit_iff Z real idx row sr (br t h) sB).mpr h⟩,
      fun ⟨tr,h⟩ => (gh_norm_column_bit_iff Z real idx row sr tr sB).mp h⟩⟩

/-- GhSlideLength without the old-carrier membership condition. -/
def GhAmbientSlideLength (R ζ : M.Domain) : Prop :=
  M.IsOrdinal ζ ∧ ∃ A W, M.IsSetFunctionFromTo J A R ζ ∧ M.IsSetSurjectiveOnto J A R ζ ∧
    ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) ζ A x y)

theorem gh_norm_wadge_strict_signed {w R I A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (finite : Fseq_space_d J w w I)
    (ar : M.MemberSubset A R) (br : M.MemberSubset B R) :
    WadgeStrict (D:=M) w R A B ↔
      EitherReduces (M:=M) w R A B ∧ ¬ EitherReduces (M:=M) w R B A := by
  have eq := gh_signed_iff_either_reduces Z real finite br (B:=A)
  exact ⟨fun lt => ⟨.inl lt.1,fun e => gh_not_reverse_of_wadge_strict Z real finite br lt (eq.mpr e)⟩,
    fun lt => gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad)
      ar br (fun e => lt.2 (eq.mp e))⟩

set_option maxHeartbeats 900000 in
theorem gh_norm_ambient_rank_of_columns {w R P α H ζ C : M.Domain}
    (rw : RankedWadge (D:=M) w R P α H)
    (columns : M.IsSetFunctionFromTo J C R P)
    (below : ∀ s B i, Rd_entry_d s B C → Rd_entry_d B i H → M.mem i ζ)
    (covers : ∀ i, M.mem i ζ → ∃ s B, M.mem s R ∧ Rd_entry_d s B C ∧ Rd_entry_d B i H) :
    ∃ A W, M.IsSetFunctionFromTo J A R ζ ∧ M.IsSetSurjectiveOnto J A R ζ ∧
      M.IsSetRelationOn J W R ∧
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) ζ A x y)) ∧
      (∀ x y B D, Rd_entry_d x B C → Rd_entry_d y D C →
        (Rd_entry_d x y W ↔ WadgeStrict (D:=M) w R B D)) := by
  obtain ⟨pow,ord,rank,onto,comp⟩ := rw
  obtainₛ (point) A,af,ar := ⟪s ∈ R ↦ i ∈ ζ |
    ∃ B ∈ P, rd_entry0_sat_l(s,B,C) ∧ rd_entry0_sat_l(B,i,H)⟫ using J
  case value =>
    intro s sr
    obtain ⟨B,bp,sB⟩ := columns.2.2 s sr
    obtain ⟨i,_,bi⟩ := rank.2.1 B bp
    refine ⟨i,below s B i sB bi,⟨B,bp,sB,bi⟩,?_⟩
    rintro j ⟨D,_,sD,dj⟩
    have e := columns.1.2 s B D sB sD
    exact (fn0_function_l K rank).1.2 B i j bi (e.symm ▸ dj)
  obtainₛ W,rel,wr := ⟪x,y ∈ R | GhRankLt(ζ,A,x,y)⟫ using J
  refine ⟨A,W,af,?_,rel,fun x y xr yr => (wr x y).trans (by simp only [xr,yr,true_and]),?_⟩
  · intro i iz
    obtain ⟨s,B,sr,sB,bi⟩ := covers i iz
    exact ⟨s,sr,(ar s i).mpr ⟨sr,B,columns.output_mem_of_pairMember sB,sB,bi⟩⟩
  · intro x y B D xb yd
    have xr := columns.input_mem_of_pairMember xb
    have yr := columns.input_mem_of_pairMember yd
    have bp := columns.output_mem_of_pairMember xb
    have dp := columns.output_mem_of_pairMember yd
    obtain ⟨i,ia,bi⟩ := rank.2.1 B bp
    obtain ⟨j,ja,dj⟩ := rank.2.1 D dp
    have iz := below x B i xb bi
    have jz := below y D j yd dj
    have xi := (ar x i).mpr ⟨xr,B,bp,xb,bi⟩
    have yj := (ar y j).mpr ⟨yr,D,dp,yd,dj⟩
    refine (wr x y).trans (by
      simp only [xr,yr,true_and]
      refine (show GhRankLt (M:=M) ζ A x y ↔ M.mem i j from ⟨?_,?_⟩).trans
        (comp B bp D dp i ia j ja bi dj).symm
      · rintro ⟨m,_,xm,n,_,yn,mn⟩
        exact af.1.2 x m i xm xi ▸ af.1.2 y n j yn yj ▸ mn
      · exact fun ij => ⟨i,iz,xi,j,jz,yj,ij⟩)

set_option maxHeartbeats 1300000 in
theorem gh_norm_ambient_length_of_exact_row {w R f g E U P F X α H ζ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (row : GhNormNativeRow (M:=M) w R f g E U P F)
    (rw : RankedWadge (D:=M) w R X α H) (ez : Rd_entry_d E ζ H)
    (cut : ∀ B i, Rd_entry_d B i H → (M.mem B U ↔ M.mem i ζ)) :
    GhAmbientSlideLength Z R ζ := by
  obtain ⟨spec,covers⟩ := gh_norm_native_columns Z real idx row
  obtainₛ (point) C,cf,read := ⟪s ∈ R ↦ B ∈ X | GhNormColumnSet(w,R,f,g,E,s,B)⟫ using J
  case unique =>
    intro s sr B D b d
    obtain ⟨Q,_,_,u⟩ := spec s sr
    exact (u B b).trans (u D d).symm
  case bound =>
    intro s B _ law
    exact (rw.1 B).mpr (fun t ht => ((law t).mp ht).1)
  have zα := (rw.2.2.1.bound_l ez).2
  have below s B i (sB : Rd_entry_d s B C) (bi : Rd_entry_d B i H) : M.mem i ζ := by
    obtain ⟨sr,b⟩ := (read s B).mp sB
    obtain ⟨B',bu,_,u⟩ := spec s sr
    exact (cut B i bi).mp ((u B b).symm ▸ bu)
  have all i (iz : M.mem i ζ) : ∃ s B, M.mem s R ∧ Rd_entry_d s B C ∧ Rd_entry_d B i H := by
    obtain ⟨B,bp,bi⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zα i iz)
    obtain ⟨s,sr,b⟩ := covers B ((cut B i bi).mpr iz) ((rw.1 B).mp bp)
    exact ⟨s,B,sr,(read s B).mpr ⟨sr,b⟩,bi⟩
  obtain ⟨A,W,af,ao,_,comp,_⟩ := gh_norm_ambient_rank_of_columns Z rw cf below all
  exact ⟨rw.2.1.mem zα,A,W,af,ao,comp⟩

#print axioms gh_norm_column_bit_iff
#print axioms gh_norm_native_columns
#print axioms gh_norm_wadge_strict_signed
#print axioms gh_norm_ambient_rank_of_columns
#print axioms gh_norm_ambient_length_of_exact_row
end UltimateL.Intro.RankMarker
