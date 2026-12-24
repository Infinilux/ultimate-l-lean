import UBScaleScaleSource
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsorption
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A κ : M.Domain}
include C in
private theorem cover_parameters (xs : List M.Domain) :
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
private theorem source_for_all_tests (pc : Wd_proper_d I)
    (real : Baire_d I w R) (tree : AllTreeTests Z w A)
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
    tree P U ord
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
private theorem native_absorbed_pair (pc : Wd_proper_d I)
    (real : Baire_d I w R) (tree : AllTreeTests Z w A)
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
  obtain ⟨_,_,_,_,_,_,_,_,_,_,source,law⟩ := source_for_all_tests C pc real tree ok wk
  obtain ⟨_,_,_,H,Y,F,T,S,U,pair,_⟩ := Cr_generic_source_d.absorption_l C real.1 source
  refine ⟨H,Y,F,T,S,U,pair.pair,pair.words,pair.positive,pair.negative,
    pair.countable,pair.specified,?_⟩
  intro x fx
  obtain ⟨a,b,c,d⟩ := pair.exactness x fx
  obtain ⟨p,q⟩ := law x fx
  exact ⟨a.symm.trans p,b.symm.trans q,p.symm.trans (a.trans c),q.symm.trans (b.trans d)⟩



include C in
theorem high_complement_of_ub_tests (pc : Wd_proper_d I)
    (real : Baire_d I w R) (tree : AllTreeTests Z w A) : HighComplementSource C w A := by
  intro k ok wk
  obtain ⟨H,Y,F,T,S,V,pair,space,pos,neg,size,rows,laws⟩ := native_absorbed_pair C pc real tree ok wk
  exact ⟨H,Y,F,S,V,pair,space,neg,size,fun μ hm => by
    obtain ⟨n,X,nw,words,maximal,complete⟩ := rows μ hm
    exact ⟨n,X,nw,(rq_words_l Z).mpr words,maximal,complete⟩,
    fun x fx => (laws x fx).2.2.2.symm⟩
set_option maxHeartbeats 12000000 in
include C in
theorem ub_source_least_comparisons_l (pc : Wd_proper_d I) (real : Baire_d I w R)
    (count : ∃ host : Nat → M.Domain, Function.Surjective host)
    (tree : AllTreeTests Z w A) :
    ∃ Λ Y F T f g, M.IsOrdinal Λ ∧ M.IsCartesianProduct I Y w Λ ∧ Fseq_space_d I w Y F ∧
      Tree_d F T ∧ Kc_index_d I w f g ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T x ↔ M.mem x A)) ∧
      ∀ n, M.mem n w → ∃ B, M.MemberSubset B R ∧ AllTreeTests Z w B ∧
        ∀ r x y, ScaleDecode w f g r x y →
          (M.mem r B ↔ ScaleComparison Z w Λ Y F T n x y) :=
  measured_source_ub_comparisons_l C pc real count (high_complement_of_ub_tests C pc real tree)
#print axioms high_complement_of_ub_tests
#print axioms ub_source_least_comparisons_l
end UltimateL.HODSeat.UBScaleSource

