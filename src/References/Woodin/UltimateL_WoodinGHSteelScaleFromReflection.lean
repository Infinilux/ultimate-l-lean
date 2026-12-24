import UltimateL_WoodinGHSteelUniformAttempt
import UltimateL_WoodinGHSteelODTreeRecode
import UltimateL_WoodinGHSteelJointMatrix
import UltimateL_WoodinPointwiseODScale

/-! The positive tree construction in the proof of Steel, Derived Model
Theorem, Lemma 7.2. The actual pointwise SCS reflection is the premise
of that lemma, not a consequence of this construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 9000000 in
/-- For a fixed pool of presentations, the finite-attempt construction
gives one ordinary OD ordinal tree for all real inputs. Its branches
certify truth for a genuine accepted set, not merely finitely many
consistent attempts at such a set. -/
theorem gh_steel_uniform_matrix_tree {w R θ P I D X : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pt : M.mem P θ) (idx : Fseq_space_d J w w I) (num : GhNumbered Z θ D)
    (ox : Od_d X) (cover : GhPoolCover Z R X) (fam : GhFamily (M:=M) w P I D X)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M:=M) w v) :
    ∃ β Y H S, M.IsOrdinal β ∧ M.IsCartesianProduct J Y w β ∧ Fseq_space_d J w Y H ∧
      Od_d S ∧ Tree_d H S ∧ ∀ x, M.mem x R →
        (Tp_projection_d J w w Y H S x ↔
          ∃ F B, M.mem F X ∧ GhAcceptedSet (M:=M) w R P F B ∧ Rt_truth_d B R φ (v x)) := by
  have hw := real.1
  obtain ⟨q,T,E,tr,law⟩ := gh_family_matrix Z real ad dc th pt idx ox cover fam (.neg φ) names
  obtain ⟨κ,kt,p,pt',Q,B,pairQ,spaceB,flip,_⟩ := gh_flip_family Z real ad dc th tr.1.1 idx
    (gh_numbered_cover Z real th tr.1.2.2.2.1)
  obtain ⟨DP,dp⟩ := ZF.exists_cartesianProduct Z J D p
  obtain ⟨C,pair⟩ := ZF.exists_cartesianProduct Z J w DP
  obtain ⟨H,words⟩ := ZF.fseq_space_exists_l J Z hw C
  obtain ⟨F₁,space⟩ := ZF.fseq_space_exists_l J Z hw DP
  obtain ⟨N,on,enum⟩ := gh_schedule Z hw
  obtain ⟨S,st,read⟩ := gh_steel_uniform_attempt_tree Z w N X q T κ Q B p DP C H
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have op := od_ordinal_l Z (th.1.mem pt')
  have oq := od_ordinal_l Z (th.1.mem tr.1.1)
  have oκ := od_ordinal_l Z (th.1.mem kt)
  have oQ := gh_cartesian_od Z hw ow oq pairQ
  have oB := gh_words_od Z hw oQ spaceB
  have oDP := gh_cartesian_od Z hw num.1 op dp
  have oC := gh_cartesian_od Z hw ow oDP pair
  have oH := gh_words_od Z hw oC words
  have oT := tr.1.2.1
  have odds : ∀ i : Fin 12, Od_d ([w,N,X,q,T,κ,Q,B,p,DP,C,H].get i) :=
    Fin.cases ow (Fin.cases on (Fin.cases ox (Fin.cases oq (Fin.cases oT (Fin.cases oκ (Fin.cases oQ (Fin.cases oB (Fin.cases op (Fin.cases oDP (Fin.cases oC (Fin.cases oH (fun i => i.elim0))))))))))))
  have oS := gh_steel_uniform_attempt_tree_od Z hw odds read
  have each := gh_cartesian_members_od Z hw
    (gh_numbered_members_od Z hw th.1 num) (fun a ap => od_ordinal_l Z ((th.1.mem pt').mem ap)) dp
  obtain ⟨β,Y,H',S',ob,py,hs,os,tree,proj⟩ := gh_ordinal_od_tree_recode Z hw oDP each pair words oS st
  refine ⟨β,Y,H',S',ob,py,hs,os,tree,fun x xr => (proj x).trans ?_⟩
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  refine (gh_steel_uniform_attempt_projection Z hw idx enum dp pair space words fam tr read xf).trans ?_
  have test {F U : M.Domain} (fx : M.mem F X) (readU : GhAcceptedSet (M:=M) w R P F U) :
      (∃ t, GhCandidate (M:=M) w X q T κ Q B p x F t) ↔ Rt_truth_d U R φ (v x) := by
    obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
    obtain ⟨af,pres⟩ := tr.1.2.2.2.2.2 F A fa
    obtain ⟨L,h⟩ := flip A (fun _ _ su => (af.bound_l su).2) pres
    exact (gh_candidate_run Z hw xf h fa tr).trans ((not_congr (law F U fx readU x xr)).trans Classical.not_not)
  constructor
  · rintro ⟨F,t,good⟩
    obtain ⟨get,readU⟩ := gh_accepted_sets Z w R P
    exact ⟨F,get F,good.1,readU F,(test good.1 (readU F)).mp ⟨t,good⟩⟩
  · rintro ⟨F,U,fx,readU,truth⟩
    obtain ⟨t,good⟩ := (test fx readU).mpr truth
    exact ⟨F,t,good⟩

set_option maxHeartbeats 9500000 in
/-- Pointwise presented witnesses yield the actual pointwise sound OD
trees required by the positive part of Steel 7.2. The input naming is
fixed across all trees, including at arguments different from the
witnessed point. -/
theorem gh_steel_pointwise_od_trees_of_presented {w R θ A S U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M:=M) w v) (ur : M.MemberSubset U R)
    (sound : ∀ x, M.mem x R → ∀ B, GhPresented Z w R θ B → Rt_truth_d B R φ (v x) → M.mem x U)
    (witness : ∀ x, M.mem x U → ∃ B, GhPresented Z w R θ B ∧ Rt_truth_d B R φ (v x)) :
    ∀ x, M.mem x U → ∃ β Q F T, M.IsOrdinal β ∧ M.IsCartesianProduct J Q w β ∧
      Fseq_space_d J w Q F ∧ Od_d T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d J w w Q F T y → M.mem y U) ∧ Tp_projection_d J w w Q F T x := by
  intro x xu
  obtain ⟨B,⟨P,pt,I,F,idx,pres,read⟩,truth⟩ := witness x xu
  obtain ⟨C,tab⟩ := pres.1
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z real sub seed all th idx
    minimum ad dc pt tab pres.2.1
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z real.1 od
    (fun y hy => (each y hy).2) th gf onto
  have num : GhNumbered Z θ D := ⟨od,β,bt,H,oh,bij⟩
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) idx
  obtain ⟨X,ox,fam⟩ := gh_family Z real.1 (th.1.mem pt) oi od
  obtain ⟨κ,Q,W,T,ok,pq,ws,ot,tt,law⟩ := gh_steel_uniform_matrix_tree Z real ad dc th pt idx num
    ox (gh_family_cover Z real ad th idx num fam) fam φ names
  refine ⟨κ,Q,W,T,ok,pq,ws,ot,tt,?_,(law x (ur x xu)).mpr ⟨F,B,gh_in_family Z fam pres pool,read,truth⟩⟩
  intro y hit
  obtain ⟨b,bf,bt',left⟩ := hit
  have yr := (real.2 y).mpr left.1
  obtain ⟨G,Y,gx,readY,ytruth⟩ := (law y yr).mp ⟨b,bf,bt',left⟩
  exact sound y yr Y ⟨P,pt,I,G,idx,((fam G).mp gx).2,readY⟩ ytruth

set_option maxHeartbeats 9000000 in
/-- Steel 7.2 pointwise cover from a genuinely SCS reflected witness. -/
theorem gh_woodin_pointwise_od_trees_of_scs_reflection {w R θ A S U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M:=M) w v) (ur : M.MemberSubset U R)
    (sound : ∀ x, M.mem x R → ∀ B, M.MemberSubset B R → Rt_truth_d B R φ (v x) → M.mem x U)
    (reflect : ∀ x, M.mem x U → ∃ B, GhTwoSuslin Z w R B ∧ Rt_truth_d B R φ (v x)) :
    ∀ x, M.mem x U → ∃ β Q F T, M.IsOrdinal β ∧ M.IsCartesianProduct J Q w β ∧
      Fseq_space_d J w Q F ∧ Od_d T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d J w w Q F T y → M.mem y U) ∧ Tp_projection_d J w w Q F T x := by
  apply gh_steel_pointwise_od_trees_of_presented Z real ad dc th sub seed all minimum φ names ur
  · intro x xr B h truth
    obtain ⟨_,_,_,_,_,_,rd⟩ := h
    exact sound x xr B (fun y hy => ((rd y).mp hy).1) truth
  · intro x xu
    obtain ⟨B,two,truth⟩ := reflect x xu
    exact ⟨B,(gh_martin_two_suslin Z real ad dc th two).1,truth⟩

set_option maxHeartbeats 9000000 in
/-- The same-model OD specialization of the positive part of 7.2.
A given OD section receives a native vector semiscale. The lemma
does not assert a pointclass-definable pair of norm comparison graphs:
its reported output is the actual native coordinate-limit law. -/
theorem gh_woodin_native_semiscale_of_scs_reflection {w R θ A S U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M:=M) w v) (ur : M.MemberSubset U R) (odu : Od_d U)
    (sound : ∀ x, M.mem x R → ∀ B, M.MemberSubset B R → Rt_truth_d B R φ (v x) → M.mem x U)
    (reflect : ∀ x, M.mem x U → ∃ B, GhTwoSuslin Z w R B ∧ Rt_truth_d B R φ (v x)) :
    ∃ η G, M.IsOrdinal η ∧ M.IsSetRelation J G ∧ Od_d G ∧
      (∀ x, M.mem x U ↔ ∃ h, Rd_entry_d x h G) ∧
      (∀ x h, Rd_entry_d x h G → Fn0_d w w x ∧ Fn0_d w η h) ∧ ScaleCoordinateLimit w η U G :=
  od_norms_from_unbounded_pointwise_same_model_od_trees Z real.1 odu
    (gh_woodin_pointwise_od_trees_of_scs_reflection Z real ad dc th sub seed all minimum φ names ur sound reflect)

#print axioms gh_steel_uniform_matrix_tree
#print axioms gh_steel_pointwise_od_trees_of_presented
#print axioms gh_woodin_pointwise_od_trees_of_scs_reflection
#print axioms gh_woodin_native_semiscale_of_scs_reflection
end UltimateL.Intro.RankMarker
