import UltimateL_WoodinGHDiagonalRank
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Filter.Finite

/-! Finite checks in the same-N diagonal argument. Indices are internal
ordinals/finite sets. Their joint measure-one set uses native finite
choice and native finite intersection, not an external Lean list. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_diagonal_finite_relation_meet {w D U X R : M.Domain}
    (hw : M.IsOmega w) (base : FilterZF.Base_d (ℳ:=M) D U)
    (finite : Finite_d J w X)
    (each : ∀ x, M.mem x X → ∃ B, M.mem B U ∧ ∀ d, M.mem d B → Rd_entry_d x d R) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ x, M.mem x X → Rd_entry_d x d R := by
  obtain ⟨n,nw,e,inj⟩ := finite
  obtainₛ V,un := ⟪n ∪ U⟫
  obtainₛ T,_rel,read := ⟪i,B ∈ V | i ∈ n ∧ B ∈ U ∧ (∀ x ∈ X,
    rd_entry0_sat_l(x,i,e) → ∀ d ∈ B, rd_entry0_sat_l(x,d,R))⟫ using J
  have take i (in' : M.mem i n) : ∃ B, M.mem B U ∧ Rd_entry_d i B T := by
    by_cases used : ∃ x, M.mem x X ∧ Rd_entry_d x i e
    · obtain ⟨x,hx,xi⟩ := used
      obtain ⟨B,bu,hit⟩ := each x hx
      exact ⟨B,bu,(read i B).mpr ⟨(un i).mpr (.inl in'),(un B).mpr (.inr bu),
        in',bu,fun y _ yi d db => inj.2 x y i xi yi ▸ hit d db⟩⟩
    · exact ⟨D,base.top,(read i D).mpr ⟨(un i).mpr (.inl in'),(un D).mpr (.inr base.top),
        in',base.top,fun x hx xi => (used ⟨x,hx,xi⟩).elim⟩⟩
  obtain ⟨F,ff,sub⟩ := ZF.finite_choice_l J Z hw nw take
  obtain ⟨B,bu,common⟩ := FilterZF.finite_meet_l Z hw base n nw F (fn0_of_function_l K ff)
  refine ⟨B,bu,fun d db x hx => ?_⟩
  obtain ⟨i,ih,xi⟩ := inj.1.2.2 x hx
  obtain ⟨A,_,ia⟩ := ff.2.2 i ih
  obtain ⟨p,pia,pf⟩ := ia
  exact ((read i A).mp ⟨p,pia,sub p pf⟩).2.2.2.2 x hx xi d (common i A ih ⟨p,pia,pf⟩ d db)

/-- F is a word of representatives and A its word of quotient addresses.
Global and local relations use a common list of binary labels. Unary
tests are binary diagonal predicates. L indexes the local relations
by (coordinate, relation index). -/
set_predicate GhSliceCoordinate / ghSliceCoordinate_m (F d i x) in M :=
  ⟪∃ f, rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(d,x,f)⟫

set_predicate GhSliceGlobalAtom / ghSliceGlobalAtom_m (A G k i j) in M :=
  ⟪∃ x y R, rd_entry0_sat_l(i,x,A) ∧ rd_entry0_sat_l(j,y,A) ∧
    rd_entry0_sat_l(k,R,G) ∧ rd_entry0_sat_l(x,y,R)⟫

set_predicate GhSliceLocalAtom / ghSliceLocalAtom_m (F L d k i j) in M :=
  ⟪∃ x y p R, GhSliceCoordinate(F,d,i,x) ∧ GhSliceCoordinate(F,d,j,y) ∧
    kpair0_sat_l(p,d,k) ∧ rd_entry0_sat_l(p,R,L) ∧ rd_entry0_sat_l(x,y,R)⟫

private set_predicate GhSliceAtomTask / ghSliceAtomTask_m (A G F L p d) in M :=
  ⟪∃ k i j q, kpair0_sat_l(p,k,q) ∧ kpair0_sat_l(q,i,j) ∧
    (GhSliceGlobalAtom(A,G,k,i,j) ↔ GhSliceLocalAtom(F,L,d,k,i,j))⟫

include Z in
theorem gh_diagonal_signed_atom_large {D U A G F L k i j : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (atom : GhSliceGlobalAtom (M:=M) A G k i j ↔
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceLocalAtom (M:=M) F L d k i j) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ GhSliceLocalAtom (M:=M) F L d k i j) := by
  by_cases true' : GhSliceGlobalAtom (M:=M) A G k i j
  · obtain ⟨B,bu,law⟩ := atom.mp true'
    exact ⟨B,bu,fun d db => ⟨fun _ => law d db,fun _ => true'⟩⟩
  · obtainₛ P,pow := ⟪𝒫(D)⟫
    obtainₛ B,read := ⟪d ∈ D | GhSliceLocalAtom(F,L,d,k,i,j)⟫
    obtainₛ C,opp := ⟪d ∈ D | d ∉ B⟫
    rcases FilterZF.maximal_decides_d K pow ultra
      (fun d db => ((read d).mp db).1) opp with bu|cu
    · exact (true' (atom.mpr ⟨B,bu,fun d db => ((read d).mp db).2⟩)).elim
    · exact ⟨C,cu,fun d dc => ⟨fun h => (true' h).elim,fun loc =>
        (((opp d).mp dc).2 ((read d).mpr ⟨((opp d).mp dc).1,loc⟩)).elim⟩⟩

include Z in
/-- All positive and negative tests of the extended finite tableau
hold simultaneously on one actual large set. The number of rows and
the word length are internal finite ordinals. -/
theorem gh_diagonal_finite_atom_agreement {w D U n m A G F L : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (nw : M.mem n w) (mw : M.mem m w)
    (atom : ∀ k, M.mem k n → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ ∃ B, M.mem B U ∧
        ∀ d, M.mem d B → GhSliceLocalAtom (M:=M) F L d k i j)) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ k, M.mem k n → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ GhSliceLocalAtom (M:=M) F L d k i j) := by
  let base := ultra.1.base_l
  obtainₛ P,pp := ⟪m × m⟫ using J
  obtainₛ Q,qp := ⟪n × P⟫ using J
  have mn : Finite_d J w m := ⟨m,mw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have nn : Finite_d J w n := ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have fp := ZF.finite_product_l J Z hw mn mn pp
  have fq := ZF.finite_product_l J Z hw nn fp qp
  obtainₛ V,un := ⟪Q ∪ D⟫
  obtainₛ R,_rel,read := ⟪p,d ∈ V | GhSliceAtomTask(A,G,F,L,p,d)⟫ using J
  have each p (pq : M.mem p Q) : ∃ B, M.mem B U ∧ ∀ d, M.mem d B → Rd_entry_d p d R := by
    obtain ⟨k,kn,q,qP,pair⟩ := (qp p).mp pq
    obtain ⟨i,im,j,jm,pr⟩ := (pp q).mp qP
    obtain ⟨B,bu,good⟩ := gh_diagonal_signed_atom_large Z ultra (atom k kn i im j jm)
    exact ⟨B,bu,fun d db => (read p d).mpr ⟨(un p).mpr (.inl pq),
      (un d).mpr (.inr (base.bounds B bu d db)),k,i,j,q,pair,pr,good d db⟩⟩
  obtain ⟨B,bu,good⟩ := gh_diagonal_finite_relation_meet Z hw base fq each
  refine ⟨B,bu,fun d db k kn i im j jm => ?_⟩
  obtain ⟨q,pr⟩ := J.total i j
  obtain ⟨p,pair⟩ := J.total k q
  have pq := (qp p).mpr ⟨k,kn,q,(pp q).mpr ⟨i,im,j,jm,pr⟩,pair⟩
  obtain ⟨_,_,k',i',j',q',pair',pr',agree⟩ := (read p d).mp (good d db p pq)
  obtain ⟨rfl,rfl⟩ := J.injective pair pair'
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  exact agree

#print axioms gh_diagonal_finite_relation_meet
#print axioms gh_diagonal_signed_atom_large
#print axioms gh_diagonal_finite_atom_agreement
end UltimateL.Intro.RankMarker
