import UltimateL_TdRejectionSupport
import UltimateL_SteelLabelMapBuild

/-! A finite word records the real in its left coordinate and a coherent
sequence of points in its right coordinate. For each position the point
is constrained by the support chosen for the preceding real prefix. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}

set_predicate SupportedLeft / supportedLeft_m (q k x) in M :=
  ⟪∃ p a, rd_entry0_sat_l(k,p,q) ∧ kpair0_sat_l(p,x,a)⟫

set_predicate SupportedRight / supportedRight_m (q k a) in M :=
  ⟪∃ p x, rd_entry0_sat_l(k,p,q) ∧ kpair0_sat_l(p,x,a)⟫

set_predicate SupportedWord / supportedWord_m (w labels supports p q) in M :=
  ⟪(∀ k j a b, KP.succ0_sat_l(j,k) → SupportedRight(q,k,a) →
      SupportedRight(q,j,b) → rd_entry0_sat_l(b,a,p)) ∧
    (∀ k n s a L, SupportedRight(q,k,a) → rd_entry0_sat_l(n,s,labels) →
      fn0_sat_l(k,w,s) → (∀ i x, rd_entry0_sat_l(i,x,s) → SupportedLeft(q,i,x)) →
      rd_entry0_sat_l(n,L,supports) → a ∈ L)⟫

theorem SupportedWord.subset {w labels supports p q t : M.Domain}
    (good : SupportedWord (M := M) w labels supports p q) (sub : M.MemberSubset t q) :
    SupportedWord (M := M) w labels supports p t := by
  have lift {k r} (edge : Rd_entry_d (M := M) k r t) : Rd_entry_d (M := M) k r q := by
    obtain ⟨z, hp, hz⟩ := edge
    exact ⟨z,hp,sub z hz⟩
  have right {k a} (h : SupportedRight (M := M) t k a) : SupportedRight (M := M) q k a := by
    obtain ⟨p,x,hp,ha⟩ := h
    exact ⟨p,x,lift hp,ha⟩
  refine ⟨fun k j a b sj ka jb => good.1 k j a b sj (right ka) (right jb), ?_⟩
  intro k n s a L ka ns fs onPrefix nl
  refine good.2 k n s a L (right ka) ns fs ?_ nl
  intro i x ix
  obtain ⟨p,a,ip,pa⟩ := onPrefix i x ix
  exact ⟨p,a,lift ip,pa⟩

theorem exists_supported_tree (Z : M.Models ZF) (w labels supports p F : M.Domain) :
    ∃ T, Tree_d F T ∧
      ∀ q, M.mem q T ↔ M.mem q F ∧ SupportedWord (M := M) w labels supports p q := by
  obtainₛ T, nodes := ⟪q ∈ F | SupportedWord(w,labels,supports,p,q)⟫
  refine ⟨T, ⟨fun q h => ((nodes q).mp h).1, ?_⟩, nodes⟩
  intro q hq t ht sub
  exact (nodes t).mpr ⟨ht, ((nodes q).mp hq).2.subset sub⟩

/-- Every branch of the supported tree projects to a real in A.
A branch over a rejected real would give a point thread through the
simultaneous rejection supports. -/
theorem InternalRealTower.mem_of_supported_projection
    (CM : M.Models ZFC)
    {w R A κ x B Y V P H Q F T : M.Domain}
    {d : RQNodeData (M := M) w R A κ} {maps : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d maps x)
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (hx : M.mem x R)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (fnV : Fn0_d (M := M) B Y V)
    (rows : ∀ y f, Rd_entry_d (M := M) y f V → RejectionRow w d.X d.Q d.p d.G y f)
    (fnH : Fn0_d (M := M) w P H)
    (support : ∀ (n : NodeIndex (M := M) w) L, Rd_entry_d (M := M) n.val L H →
      ∀ a, M.mem a L → ∀ y, M.mem y B → ∀ m, M.mem m w →
        RecordedDrop (M := M) d.Q d.p V y m n.val a)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Q w d.X)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w Q F)
    (nodes : ∀ q, M.mem q T → SupportedWord (M := M) w d.Q H d.p q)
    (proj : Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w Q F T x) :
    M.mem x A := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let K := ZF.modelsKP Z
  apply Classical.byContradiction
  intro notIn
  obtain ⟨q,qFn,branch,left⟩ := proj
  obtain ⟨b,right⟩ := tp_right_l I Z pair qFn
  refine tw.no_thread_through_rejection_support CM real hx ((bad x).mpr ⟨hx,notIn⟩)
    fnV rows fnH support ⟨b,fn0_of_function_l K right.1,?_,?_⟩
  · intro k j a a' _ hj succ ka ja
    obtain ⟨l,succ',hl⟩ := real.1.1.2 j hj
    obtain ⟨t,ht,cut⟩ := (tree_branch_l I Z real.1 words qFn).mp branch l hl
    have jl := succ'.predecessor_mem
    have kl' : M.mem k l := ((real.1.isOrdinal K).mem hl).transitive j jl k succ.predecessor_mem
    have rightAt (i z : M.Domain) (hi : M.mem i l) (edge : Rd_entry_d (M := M) i z b) :
        SupportedRight (M := M) t i z := by
      obtain ⟨v,y,iv,yz⟩ := (right.2 i z).mp edge
      exact ⟨v,y,(cut.2 i v).mpr ⟨hi,iv⟩,yz⟩
    exact (nodes t ht).1 k j a a' succ (rightAt k a kl' ka) (rightAt j a' jl ja)
  · intro k n a L kn ka nl
    have hk := (tw.labelTowerFn.bound_l kn).1
    obtain ⟨j,succ,hj⟩ := real.1.1.2 k hk
    obtain ⟨t,ht,cut⟩ := (tree_branch_l I Z real.1 words qFn).mp branch j hj
    obtain ⟨s,ks,ns⟩ := (tw.labelTower_spec k n).mp kn
    obtain ⟨_,sFn,sx⟩ := (tw.prefix_spec k s).mp ks
    obtain ⟨v,y,kv,ya⟩ := (right.2 k a).mp ka
    refine (nodes t ht).2 k n s a L ⟨v,y,(cut.2 k v).mpr ⟨succ.predecessor_mem,kv⟩,ya⟩
      ((maps.label_spec s n).mp ns).2 sFn ?_ nl
    intro i u iu
    have hi : M.mem i k := (sFn.bound_l iu).1
    have hij : M.mem i j := ((real.1.isOrdinal K).mem hj).transitive k succ.predecessor_mem i hi
    have ix : Rd_entry_d (M := M) i u x := by
      obtain ⟨e,kpair,he⟩ := iu
      exact ⟨e,kpair,sx e he⟩
    obtain ⟨v,a',iv,va⟩ := (left.2 i u).mp ix
    exact ⟨v,a',(cut.2 i v).mpr ⟨hij,iv⟩,va⟩

/-- Build a single positive tree from a representation whose index set
has room for the product of the real space with ω. The node supports
are large, and the tree has no projection outside A. -/
theorem exists_supported_positive_tree (CM : M.Models ZFC)
    {w R A κ J f : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (d : RQNodeData (M := M) w R A κ)
    (index : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) J R w)
    (bound : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f J κ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
    ∃ P H Q F T,
      Fn0_d (M := M) w P H ∧
      (∀ (n : NodeIndex (M := M) w) L, Rd_entry_d (M := M) n.val L H →
        M.mem L (d.measures n) ∧ M.MemberSubset L d.X) ∧
      M.IsCartesianProduct I Q w d.X ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      (∀ q, M.mem q T ↔ M.mem q F ∧ SupportedWord (M := M) w d.Q H d.p q) ∧
      ∀ x, Fn0_d (M := M) w w x → Tp_projection_d I w w Q F T x → M.mem x A := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let K := ZF.modelsKP Z
  obtain ⟨B,Y,V,bad,fnV,rows⟩ := exists_rejection_table CM d
  obtain ⟨J',prod⟩ := ZF.exists_cartesianProduct Z I B w
  have sub : M.MemberSubset J' J := by
    intro v hv
    obtain ⟨x,hx,n,hn,pair⟩ := (prod v).mp hv
    exact (index v).mpr ⟨x,((bad x).mp hx).1,n,hn,pair⟩
  obtain ⟨ι,hι⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨e,he⟩ := ZF.exists_compositionInjection Z I hι bound
  have complete (n : NodeIndex (M := M) w) : CompleteOn (M := M) J' (d.measures n) :=
    CompleteOn.of_index_injection Z (d.good n).1.1.2.1 (d.good n).2 he
  obtain ⟨P,H,_,fnH,support⟩ := rejection_support_table CM d fnV rows prod complete
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct Z I w d.X
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l I Z real.1 Q
  obtain ⟨T,tree,nodes⟩ := exists_supported_tree Z w d.Q H d.p F
  refine ⟨P,H,Q,F,T,fnH,?_,pair,words,tree,nodes,?_⟩
  · intro n L nl
    have h := support n L nl
    exact ⟨h.1,fun a ha => ((h.2 a).mp ha).1⟩
  · intro x fx proj
    have hx := (real.2 x).mpr (fn0_function_l K fx)
    obtain ⟨maps,tw,_,_⟩ := d.exists_realTower_of_mem Z real hx
    exact tw.mem_of_supported_projection CM real hx bad fnV rows fnH
      (fun n L nl a ha => (((support n L nl).2 a).mp ha).2) pair words
      (fun q hq => ((nodes q).mp hq).2) proj

#print axioms exists_supported_tree
#print axioms exists_supported_positive_tree
#print axioms InternalRealTower.mem_of_supported_projection
end UltimateL.Sealing.Measure
