import UltimateL_TreeComplement
import UltimateL_RQRunCodes
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsorption
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # Woodin's weak representation in the countable-pool convention

The two trees are chosen for a single collapse below the second Woodin.
The rank at which the cover is reflected is chosen *after* both trees.
The absorption theorem can then be used without a sharp predicate or
external accessibility of any model ordinal.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A κ : M.Domain}

include C in
theorem cover_parameters (xs : List M.Domain) :
    ∃ α V, V_d I α V ∧ ∀ x, x ∈ xs → M.mem x V := by
  induction xs with
  | nil =>
    obtain ⟨x,_⟩ := KP.exists_empty (ZF.modelsKP Z)
    obtain ⟨α,V,r,_⟩ := ZF.v_cover_l I Z x
    exact ⟨α,V,r,by simp⟩
  | cons x xs ih =>
    obtain ⟨_,V,_,old⟩ := ih
    obtain ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP Z) x V
    obtain ⟨α,W,r,pw⟩ := ZF.v_cover_l I Z p
    have tr := v_transitive_l I r
    refine ⟨α,W,r,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr p pw _ ((hp _).mpr (.inl rfl))
    · exact tr V (tr p pw V ((hp V).mpr (.inr rfl))) y (old y h)

/-- Obtain a generic source for these very projections. The arbitrary
set A need not be definable in the hull. -/
theorem generic_source_of_treeBaire (pc : Wd_proper_d I)
    (real : Baire_d I w R) (tree : TreeBaire Z w R A)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ) :
    ∃ c W P U H Y F T S δ, Cr_generic_source_d C real.1 c W P U H Y F T S κ δ ∧
      ∀ x, Fn0_d w w x →
        (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A) := by
  have hw := real.1
  obtain ⟨δ,kd,wd⟩ := pc κ ok
  obtain ⟨P,ps⟩ := ZF.fseq_space_exists_l I Z hw δ
  obtain ⟨U,order,ord,_⟩ := subset_order_l M Z P
  obtain ⟨H,Y,F,T,S,_,pair,words,pos,neg,truth,cover⟩ :=
    (treeBaire_iff C real).mp tree P U ord
  obtain ⟨β,V,rV,mem⟩ := cover_parameters C [δ,w,P,U,H,Y,F,T,S]
  obtain ⟨θ,lt,w₀,W,hw₀,wθ,reg,strong,rW,_⟩ := pc β (v_ordinal_l I rV)
  have same : w₀ = w := hw₀.eq_l Z.1 hw
  subst w₀
  obtain ⟨c,E,src,cert⟩ := zc_inaccessible_l C hw wθ reg strong rW
  have tr := v_transitive_l I rW
  have inside x (h : x ∈ [δ,w,P,U,H,Y,F,T,S]) := tr V (ZF.v_mem_l I Z rV rW lt) x (mem x h)
  let N := smdl_structure_l I (R := E) src.1.2.1
  let a : N.Domain := ⟨w,inside w (by simp)⟩
  let p : N.Domain := ⟨P,inside P (by simp)⟩
  let q : N.Domain := ⟨U,inside U (by simp)⟩
  let b : N.Domain := ⟨H,inside H (by simp)⟩
  let y : N.Domain := ⟨Y,inside Y (by simp)⟩
  let f : N.Domain := ⟨F,inside F (by simp)⟩
  let t : N.Domain := ⟨T,inside T (by simp)⟩
  let s : N.Domain := ⟨S,inside S (by simp)⟩
  have pulled := Cr_force_cover_d.pull_l C src tr a p q b y f t s hw cert pair words pos neg ord cover
  have rank : Cr_rank_cover_d C θ W c E w P U H Y F T S :=
    ⟨rW,src,cert,a.property,p.property,q.property,b.property,y.property,f.property,
      t.property,s.property,pulled⟩
  refine ⟨c,W,P,U,H,Y,F,T,S,δ,rank.hull_l C hw reg.isLimitOrdinal (inside δ (by simp))
    wd wk kd ps order pair words pos neg ?_,truth⟩
  intro x ht hs
  have ⟨_,_,_,fx⟩ := ht
  have law := truth x (fn0_of_function_l (ZF.modelsKP Z) fx.1)
  exact (law.2.mp hs) (law.1.mp ht)

/-- Both signs use the same countable pool. A witnessing row may depend
on the real. This is the weak, measured-tree conclusion. -/
theorem woodin_measured_pair (pc : Wd_proper_d I)
    (real : Baire_d I w R) (tree : TreeBaire Z w R A)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ) :
    ∃ H Y F T S U, M.IsCartesianProduct I Y w H ∧ Fseq_space_d I w Y F ∧
      Tree_d F T ∧ Tree_d F S ∧ M.CardinalLessOrEqual I U w ∧
      (∀ μ, M.mem μ U → ∃ n X, M.mem n w ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X μ ∧ Ed_complete_d κ X μ) ∧
      ∀ x, Fn0_d w w x →
        (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A) ∧
        (M.mem x A ↔ Td_measured_projection_d w H Y T U x) ∧
        (¬ M.mem x A ↔ Td_measured_projection_d w H Y S U x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,source,law⟩ := generic_source_of_treeBaire C pc real tree ok wk
  obtain ⟨_,_,_,H,Y,F,T,S,U,pair,_⟩ := Cr_generic_source_d.absorption_l C real.1 source
  refine ⟨H,Y,F,T,S,U,pair.pair,pair.words,pair.positive,pair.negative,
    pair.countable,pair.specified,?_⟩
  intro x fx
  obtain ⟨a,b,c,d⟩ := pair.exactness x fx
  obtain ⟨p,q⟩ := law x fx
  exact ⟨a.symm.trans p,b.symm.trans q,p.symm.trans (a.trans c),q.symm.trans (b.trans d)⟩


/-- Woodin's weak representation with a single internal graph on a tree
of pairs. The same pairing works at every requested degree, including
degrees above the size of any previously chosen witness tree. -/
theorem woodin_weak_homogeneous (pc : Wd_proper_d I) (real : Baire_d I w R)
    (tree : TreeBaire Z w R A) {J : M.Domain} (digits : Npair_d I w J)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ) :
    ∃ B, M.MemberSubset B R ∧ RealProjection Z R J B A ∧
      Word.HomogeneousOnTree Z w R B κ := by
  obtain ⟨P,Q,_,T,_,U,_,_,_,_,count,rows,exactness⟩ :=
    woodin_measured_pair C pc real tree ok wk
  have closed : Rq_complete_pool_d w P κ U := by
    intro μ hu
    obtain ⟨n,X,nw,space,u,c⟩ := rows μ hu
    let kp := ZF.modelsKP Z
    exact ⟨n,X,nw,fun p => (space p).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,u,c⟩
  exact Word.weak_of_pool Z (Q := Q) (D := T) real digits wk count closed
    fun x fx => (exactness x fx).2.2.1


/-- For any prescribed lower bound, put both signs on a common
Martin–Solovay rank table. The rank tree for A tests the *negative*
measured tree. Each rank witness checks every candidate and every
successive comparison, with the same quotient table for both signs. -/
theorem woodin_rank_trees (pc : Wd_proper_d I) (real : Baire_d I w R)
    (tree : TreeBaire Z w R A) {α : M.Domain} (oa : M.IsOrdinal α) :
    ∃ κ P Q F T S U L e θ C₀ J Λ Y H T' S',
      M.mem α κ ∧ M.mem w κ ∧ M.IsOrdinal κ ∧
      M.IsCartesianProduct I Q w P ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧ Tree_d F S ∧
      M.CardinalLessOrEqual I U w ∧ Rq_complete_pool_d w P κ U ∧
      Fseq_space_d I w U L ∧ M.IsSetInjectionFromTo I e L w ∧
      Rq_complement_budget_d Z w P U κ θ Λ J ∧ Rq_pool_quotients_d Z w P θ U C₀ J ∧
      M.IsOrdinal Λ ∧ M.IsCartesianProduct I Y w Λ ∧ Fseq_space_d I w Y H ∧
      Tree_d H T' ∧ Tree_d H S' ∧
      (∀ t, M.mem t T' ↔ M.mem t H ∧ Rq_complement_node_d w P Q S U e θ J Λ t) ∧
      (∀ t, M.mem t S' ↔ M.mem t H ∧ Rq_complement_node_d w P Q T U e θ J Λ t) ∧
      ∀ x, Fn0_d w w x →
        (M.mem x A ↔ Td_measured_projection_d w P Q T U x) ∧
        (¬ M.mem x A ↔ Td_measured_projection_d w P Q S U x) ∧
        (M.mem x A ↔ Tp_projection_d I w w Y H T' x) ∧
        (¬ M.mem x A ↔ Tp_projection_d I w w Y H S' x) ∧
        (M.mem x A ↔ ∃ f, Fn0_d w Λ f ∧ Rq_checks_d w P Q S U e θ J w x f) ∧
        (¬ M.mem x A ↔ ∃ f, Fn0_d w Λ f ∧ Rq_checks_d w P Q T U e θ J w x f) := by
  obtain ⟨B,_,_,μ,β,pow,_,_,_,card,wβ,mβ,size,_⟩ :=
    exists_rq_kappa_budget C (B := w) real.1
  obtain ⟨κ,ok,ak,bk⟩ : ∃ κ, M.IsOrdinal κ ∧ M.mem α κ ∧ M.mem β κ := by
    obtain ⟨d,V,r,h⟩ := cover_parameters C [α,β]
    exact ⟨d,v_ordinal_l I r,ZF.v_ordinal_height_l Z r oa (h α (by simp)),
      ZF.v_ordinal_height_l Z r card.1 (h β (by simp))⟩
  have wk := ok.transitive β bk w wβ
  have mk := ok.transitive β bk μ mβ
  obtain ⟨P,Q,F,T,S,U,pair,words,pos,neg,small,rows,law⟩ := woodin_measured_pair C pc real tree ok wk
  have pool : Rq_complete_pool_d w P κ U := by
    intro ν hv
    obtain ⟨n,X,nw,space,u,c⟩ := rows ν hv
    let kp := ZF.modelsKP Z
    exact ⟨n,X,nw,fun p => (space p).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,u,c⟩
  obtain ⟨L,e,θ,C₀,J,Λ,Y,H,seq,idx,budget,charts,oΛ,py,wy,build⟩ :=
    rq_measured_complements_l Z C real.1 small pow size ok mk wk pool
  obtain ⟨T',tr,nt,pt⟩ := build Q S
  obtain ⟨S',sr,ns,ps⟩ := build Q T
  refine ⟨κ,P,Q,F,T,S,U,L,e,θ,C₀,J,Λ,Y,H,T',S',ak,wk,ok,pair,words,pos,neg,
    small,pool,seq,idx,budget,charts,oΛ,py,wy,tr,sr,nt,ns,?_⟩
  obtain ⟨V,D,γ,prod,space,lt,sm⟩ := budget.words
  obtain ⟨_,inj⟩ := sm
  have bound : ¬ M.CardinalLessOrEqual I θ D := fun ⟨_,f⟩ =>
    ZF.cardinal_not_le_member_l I Z budget.cardinal lt
      (ZF.exists_compositionInjection Z I f inj)
  intro x fx
  obtain ⟨_,_,a,b⟩ := law x fx
  have rank (E : M.Domain) := rq_checks_exact_l Z C (Q := Q) (T := E) (x := x)
    real.1 small pow size ok mk wk pool prod space budget.cardinal.1 bound charts seq idx
    (budget.alphabet κ budget.above) budget.labels
  have positive : M.mem x A ↔ ¬ Td_measured_projection_d w P Q S U x :=
    ⟨fun h hs => (b.mpr hs) h,fun h => Classical.byContradiction fun no => h (b.mp no)⟩
  have negative := not_congr a
  exact ⟨a,b,positive.trans (pt x fx).symm,negative.trans (ps x fx).symm,
    positive.trans (rank S).symm,negative.trans (rank T).symm⟩

end UltimateL.Sealing.Measure
