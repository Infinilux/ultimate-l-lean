import UltimateL_WoodinPreservation
import UltimateL_SteelForcingLift
import UltimateL_LevyCollapse
import UltimateL_TreeComplement
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsorption
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # Measured witnesses in an ordinary set-forcing extension
The rank/source selection and absorption below are the reusable proof of
`Measure.woodin_measured_pair` (merged PR #2). Its countable-tower and
Martin–Solovay clients are intentionally not required here. Source:
https://github.com/Infinilux/ultimate-l-lean/pull/2/files
(`UltimateL_WoodinMeasured.lean`, head 7552d105). The four preservation
modules are byte-identical to that same merged head.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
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
private theorem source_for_treeBaire (pc : Wd_proper_d I)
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
private theorem absorbed_pair (pc : Wd_proper_d I)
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
  obtain ⟨_,_,_,_,_,_,_,_,_,_,source,law⟩ := source_for_treeBaire C pc real tree ok wk
  obtain ⟨_,_,_,H,Y,F,T,S,U,pair,_⟩ := Cr_generic_source_d.absorption_l C real.1 source
  refine ⟨H,Y,F,T,S,U,pair.pair,pair.words,pair.positive,pair.negative,
    pair.countable,pair.specified,?_⟩
  intro x fx
  obtain ⟨a,b,c,d⟩ := pair.exactness x fx
  obtain ⟨p,q⟩ := law x fx
  exact ⟨a.symm.trans p,b.symm.trans q,p.symm.trans (a.trans c),q.symm.trans (b.trans d)⟩


section Extension
variable {P U z : M.Domain} {G : M.Domain → Prop}
  (O : Cond_order_d M P U z) (g : Generic_d M P U z G)
local_alias "E" => extension_l M Z P U z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U z G a (e.map a))

include O g ground in
/-- The proper class is inherited by *every* set-forcing extension.
The bound is chosen above the forcing, its order, its zero and the given
extension ordinal; there is no presumption that the collapse is small
at an ordinal fixed in advance. -/
theorem proper_woodins_after_forcing (pc : Wd_proper_d I) (hw : M.IsOmega w) : Wd_proper_d J := by
  intro ξ oξ
  obtain ⟨α,oa,rfl⟩ := every_ordinal_old Z O g e ground oξ
  obtain ⟨β,V,r,inside⟩ := cover_parameters C [α,P,U,z]
  obtain ⟨δ,βδ,wd⟩ := pc β (v_ordinal_l I r)
  have wd₀ := wd
  obtain ⟨_,X,_,_,_,_,rX,_⟩ := wd₀
  have subset := v_transitive_l I rX V (ZF.v_mem_l I Z r rX βδ)
  have αδ := (v_ordinal_l I rX).transitive _ βδ _ (ZF.v_ordinal_height_l Z r oa (inside α (by simp)))
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨e',ck,_,_⟩ := check_map_l O Z g gb
  have same : e'=e.map := funext fun a => (gval_check_map_l O Z g gb e' ck a (e.map a)).mp (ground a)
  subst e'
  exact ⟨e.map δ,e.mem.mpr αδ,small_woodin C hw wd rX (subset _ (inside P (by simp)))
    (subset _ (inside U (by simp))) (subset _ (inside z (by simp))) O g gb e.map e.inj e.full ck⟩

include O g ground in
/-- Both signs of arbitrary extension UB have honest countably pooled
measures of the requested completeness, without a height, tree pair,
measure pool, tower generic, or extension large-cardinal hypothesis.
The caller supplies only ground large cardinals and the actual UB set. -/
theorem forcing_weak_measured_pair (pc : Wd_proper_d I) (hw : M.IsOmega w)
    {r a t : E.Domain} (real : Baire_d J (e.map w) r)
    (sub : E.MemberSubset a r) (ub : UniversalBaire (M := E) (e.map w) r a)
    (ot : E.IsOrdinal t) (wt : E.mem (e.map w) t) :
    ∃ H Y F T S V, E.IsCartesianProduct J Y (e.map w) H ∧ Fseq_space_d J (e.map w) Y F ∧
      Tree_d F T ∧ Tree_d F S ∧ E.CardinalLessOrEqual J V (e.map w) ∧
      Rq_complete_pool_d (e.map w) H t V ∧
      ∀ x, Fn0_d (e.map w) (e.map w) x →
        (Tp_projection_d J (e.map w) (e.map w) Y F T x ↔ E.mem x a) ∧
        (Tp_projection_d J (e.map w) (e.map w) Y F S x ↔ ¬ E.mem x a) ∧
        (E.mem x a ↔ Td_measured_projection_d (e.map w) H Y T V x) ∧
        (¬ E.mem x a ↔ Td_measured_projection_d (e.map w) H Y S V x) := by
  let CE := preserves_zfc_l O C g
  have pc' := proper_woodins_after_forcing C O g e ground pc hw
  obtain ⟨H,Y,F,T,S,V,pair,space,pos,neg,size,rows,laws⟩ :=
    absorbed_pair CE pc' real ((theorem32_exact CE real sub).mp ub) ot wt
  exact ⟨H,Y,F,T,S,V,pair,space,pos,neg,size,fun μ hm => by
    obtain ⟨n,X,nw,words,maximal,complete⟩ := rows μ hm
    exact ⟨n,X,nw,(rq_words_l ZE).mpr words,maximal,complete⟩,laws⟩

end Extension
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
