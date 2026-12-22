import UltimateL_SteelLabelTower
import YesMetaZFC.SetTheory.CollectionChoice

/-! Use a single internal table to retain rejection witnesses for all
reals outside A. At each node, completeness gives one set on which
all applicable ordinal drops hold. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}

/-- The same witness as in BadBranch, with the family of ordinal maps exposed. -/
set_predicate RejectionRow / rejectionRow_m (w X Q p G x F) in M :=
  ⟪∃ Y B, Formula.satisfies_isOrdinal_iff(Y) ∧ fn0_sat_l(w,B,F) ∧
    (∀ n ∈ w, ∀ f, rd_entry0_sat_l(n,f,F) → fn0_sat_l(X,Y,f)) ∧
    ∀ n ∈ w, ∀ m ∈ w, Step(Q,x,n,m) → ∀ f h μ, rd_entry0_sat_l(n,f,F) →
      rd_entry0_sat_l(m,h,F) → rd_entry0_sat_l(m,μ,G) → Drops(μ,p,f,h)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
/-- Collection and Choice build a model-internal table. The rejection
witnesses may originally take values in different ordinals. -/
theorem exists_rejection_table {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T) :
    ∃ B Y F, (∀ x, M.mem x B ↔ M.mem x R ∧ ¬ M.mem x A) ∧
      Fn0_d (M := M) B Y F ∧
      (∀ x f, Rd_entry_d (M := M) x f F → RejectionRow w d.X d.Q d.p d.G x f) := by
  let z := Z
  obtainₛ B, bad := ⟪x ∈ R | x ∉ A⟫ using I
  let φ : BinarySchema 5 := ⟨closedₛ rejectionRow_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun j => [w,d.X,d.Q,d.p,d.G].get j,fun _ => A⟩
  have read x f : φ.denote ρ x f ↔ RejectionRow w d.X d.Q d.p d.G x f := by
    simp only [schema_read, φ, rejectionRow_sat_l Z.1]
    rfl
  obtain ⟨Y,F,fn,rows⟩ := ZFC.collect_choice_l I CM φ ρ B (by
    intro x hx
    obtain ⟨hr,ha⟩ := (bad x).mp hx
    have no : BadBranch (M := M) w d.X d.Q d.p d.G x :=
      Classical.byContradiction (fun absent => ha ((d.test x hr).mpr absent))
    obtain ⟨α,W,f,ord,fn,values,law⟩ := no
    exact ⟨f,(read x f).mpr ⟨α,W,ord,fn,values,law⟩⟩)
  exact ⟨B,Y,F,bad,fn0_of_function_l (ZF.modelsKP Z) fn,
    fun x f xf => (read x f).mp (rows x f xf)⟩

/-- Every recorded drop for a real and one edge holds at this point. -/
set_predicate RecordedDrop / recordedDrop_m (Q p V x n m a) in M :=
  ⟪∀ F f h, rd_entry0_sat_l(x,F,V) → rd_entry0_sat_l(n,f,F) →
    rd_entry0_sat_l(m,h,F) → Step(Q,x,n,m) → Lower(p,f,h,a)⟫

include CM in
/-- One common large set at a node enforces all the recorded rejections
using that node as the upper level. The index really is a set in M. -/
theorem common_rejection_support {w R A T B Y V J : M.Domain}
    (d : RQNodeData (M := M) w R A T)
    (fn : Fn0_d (M := M) B Y V)
    (rows : ∀ x F, Rd_entry_d (M := M) x F V → RejectionRow w d.X d.Q d.p d.G x F)
    (index : M.IsCartesianProduct I J B w)
    (m : NodeIndex (M := M) w)
    (complete : CompleteOn (M := M) J (d.measures m)) :
    ∃ L, M.mem L (d.measures m) ∧
      ∀ a, M.mem a L → ∀ x n, M.mem x B → M.mem n w →
        RecordedDrop (M := M) d.Q d.p V x n m.1 a := by
  let z := Z
  let μ := d.measures m
  let label := m.val
  have filter := (d.good m).1.1
  have regions (x n : M.Domain) (hx : M.mem x B) (hn : M.mem n w) :
      ∃ L, M.mem L μ ∧ ∀ a, M.mem a L ↔
        M.mem a d.X ∧ RecordedDrop (M := M) d.Q d.p V x n m.1 a := by
    obtainₛ L, spec := ⟪a ∈ d.X | RecordedDrop(d.Q,d.p,V,x,n,label,a)⟫ using I
    refine ⟨L, ?_, spec⟩
    by_cases step : Step (M := M) d.Q x n m.1
    · obtain ⟨F, _, edge⟩ := fn.2.1 x hx
      obtain ⟨α, W, _, maps, _, drops⟩ := rows x F edge
      obtain ⟨f, _, ef⟩ := maps.2.1 n hn
      obtain ⟨h, _, eh⟩ := maps.2.1 m.1 m.2
      obtain ⟨E, large, lower⟩ := drops n hn m.1 m.2 step f h μ ef eh (d.measureRows m)
      apply filter.2.2.1 E L large
      · intro a ha
        refine (spec a).mpr ⟨filter.1 _ large a ha, ?_⟩
        intro F' f' h' edge' ef' eh' _
        have eq := unique_edge fn edge' edge
        subst F'
        rw [unique_edge maps ef' ef, unique_edge maps eh' eh]
        exact lower a ha
      · exact fun a ha => ((spec a).mp ha).1
    · apply filter.2.2.1 d.X L filter.2.1
      · exact fun a ha => (spec a).mpr ⟨ha, fun _ _ _ _ _ _ hs => (step hs).elim⟩
      · exact fun a ha => ((spec a).mp ha).1
  obtainₛ (point) F, graph, lookup := ⟪j ∈ J ↦ L ∈ μ |
    ∃ x n, kpair_sat_l(j,x,n) ∧
      ∀ a, a ∈ L ↔ a ∈ d.X ∧ RecordedDrop(d.Q,d.p,V,x,n,label,a)⟫ using I
  case value =>
    intro j hj
    obtain ⟨x,hx,n,hn,pair⟩ := (index j).mp hj
    obtain ⟨L,large,spec⟩ := regions x n hx hn
    refine ⟨L,large,⟨x,n,pair,spec⟩,?_⟩
    rintro L' ⟨x',n',pair',spec'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact Z.1.eq_of_same_members L L' fun a => (spec a).trans (spec' a).symm
  obtain ⟨L,large,read⟩ := complete F (fn0_of_function_l (ZF.modelsKP Z) graph)
  refine ⟨L,large,?_⟩
  intro a ha x n hx hn
  obtain ⟨j,pair⟩ := I.total x n
  have jJ := (index j).mpr ⟨x,hx,n,hn,pair⟩
  obtain ⟨K,_,edge⟩ := graph.2.2 j jJ
  obtain ⟨_,x',n',pair',spec⟩ := (lookup j K).mp edge
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact ((spec a).mp (read j K edge a ha)).2

include CM in
/-- Collect the node supports in one function in the ground model. -/
theorem rejection_support_table {w R A T B Y V J : M.Domain}
    (d : RQNodeData (M := M) w R A T)
    (fn : Fn0_d (M := M) B Y V)
    (rows : ∀ x F, Rd_entry_d (M := M) x F V → RejectionRow w d.X d.Q d.p d.G x F)
    (index : M.IsCartesianProduct I J B w)
    (complete : ∀ m : NodeIndex (M := M) w, CompleteOn (M := M) J (d.measures m)) :
    ∃ P H, M.IsPowerSetOf P d.X ∧ Fn0_d (M := M) w P H ∧
      ∀ (m : NodeIndex (M := M) w) L, Rd_entry_d (M := M) m.val L H →
        M.mem L (d.measures m) ∧
        ∀ a, M.mem a L ↔ M.mem a d.X ∧
          ∀ x, M.mem x B → ∀ n, M.mem n w → RecordedDrop (M := M) d.Q d.p V x n m.val a := by
  let z := Z
  obtainₛ P,power := ⟪𝒫(d.X)⟫
  obtainₛ (point) H,fnH,law := ⟪m ∈ w ↦ L ∈ P |
    ∀ a, a ∈ L ↔ a ∈ d.X ∧ ∀ x ∈ B, ∀ n ∈ w, RecordedDrop(d.Q,d.p,V,x,n,m,a)⟫ using I
  case value =>
    intro m hm
    obtainₛ L,hL := ⟪a ∈ d.X | ∀ x ∈ B, ∀ n ∈ w, RecordedDrop(d.Q,d.p,V,x,n,m,a)⟫ using I
    exact ⟨L,(power L).mpr (fun a ha => ((hL a).mp ha).1),hL,
      fun L' hL' => Z.1.eq_of_same_members L L' fun a => (hL a).trans (hL' a).symm⟩
  refine ⟨P,H,power,fn0_of_function_l (ZF.modelsKP Z) fnH,?_⟩
  intro m L edge
  have spec := ((law m.val L).mp edge).2
  refine ⟨?_,spec⟩
  obtain ⟨L₀,hL₀,drop⟩ := common_rejection_support CM d fn rows index m (complete m)
  have filter := (d.good m).1.1
  exact filter.2.2.1 L₀ L hL₀
    (fun a ha => (spec a).mpr ⟨filter.1 L₀ hL₀ a ha, fun x hx n hn => drop a ha x n hx hn⟩)
    (fun a ha => ((spec a).mp ha).1)

include CM in
/-- A coherent point thread through the rejection supports would
induce an internal descending sequence of ordinals. -/
theorem InternalRealTower.no_thread_through_rejection_support
    {w R A T B Y V x P H : M.Domain}
    {d : RQNodeData (M := M) w R A T} {maps : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d maps x)
    (real : Baire_d I w R) (hx : M.mem x R) (bad : M.mem x B)
    (fnV : Fn0_d (M := M) B Y V)
    (rows : ∀ y F, Rd_entry_d (M := M) y F V → RejectionRow w d.X d.Q d.p d.G y F)
    (fnH : Fn0_d (M := M) w P H)
    (support : ∀ (n : NodeIndex (M := M) w) L, Rd_entry_d (M := M) n.val L H →
      ∀ a, M.mem a L → ∀ y, M.mem y B → ∀ m, M.mem m w →
        RecordedDrop (M := M) d.Q d.p V y m n.val a) :
    ¬ ∃ b, Fn0_d (M := M) w d.X b ∧
      (∀ k sk a a', M.mem k w → M.mem sk w → M.SuccessorOf sk k →
        Rd_entry_d (M := M) k a b → Rd_entry_d (M := M) sk a' b →
          Rd_entry_d (M := M) a' a d.p) ∧
      (∀ k n a L, Rd_entry_d (M := M) k n tw.labelTower →
        Rd_entry_d (M := M) k a b → Rd_entry_d (M := M) n L H → M.mem a L) := by
  rintro ⟨b,fn,back,land⟩
  let z := Z
  let labelGraph := tw.labelTower
  obtain ⟨F, _, xf⟩ := fnV.2.1 x bad
  obtain ⟨α, W, _, ordMaps, values, _⟩ := rows x F xf
  obtainₛ (point) D, descend, entry := ⟪k ∈ w ↦ v ∈ α |
    ∃ n a f, rd_entry0_sat_l(k,n,labelGraph) ∧ rd_entry0_sat_l(k,a,b) ∧
      rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(a,v,f)⟫ using I
  case value =>
    intro k hk
    obtain ⟨n,hn,kn⟩ := tw.labelTowerFn.2.1 k hk
    obtain ⟨a,ha,ka⟩ := fn.2.1 k hk
    obtain ⟨f,_,nf⟩ := ordMaps.2.1 n hn
    have vf := values n hn f nf
    obtain ⟨v,hv,av⟩ := vf.2.1 a ha
    refine ⟨v,hv,⟨n,a,f,kn,ka,nf,av⟩,?_⟩
    rintro v' ⟨n',a',f',kn',ka',nf',av'⟩
    obtain rfl := unique_edge tw.labelTowerFn kn' kn
    obtain rfl := unique_edge fn ka' ka
    obtain rfl := unique_edge ordMaps nf' nf
    exact unique_edge vf av av'
  have drops k sk v v' (hk : M.mem k w) (hsk : M.mem sk w) (succ : M.SuccessorOf sk k)
      (kv : M.PairMember I k v D) (skv : M.PairMember I sk v' D) : M.mem v' v := by
    obtain ⟨_,n,a,f,kn,ka,nf,av⟩ := (entry k v).mp kv
    obtain ⟨_,n',a',f',kn',ka',nf',av'⟩ := (entry sk v').mp skv
    have hn := (tw.labelTowerFn.bound_l kn).2
    have hn' := (tw.labelTowerFn.bound_l kn').2
    obtain ⟨L,_,edge⟩ := fnH.2.1 n' hn'
    have on := support ⟨n',hn'⟩ L edge a' (land sk n' a' L kn' ka' edge) x bad n hn
    have succEq (y : M.Domain) : M.mem y sk ↔ M.mem y k ∨ y = k :=
      (succ y).trans (or_congr Iff.rfl ⟨fun h => Z.1.eq_of_same_members y k h, fun e => e ▸ fun _ => Iff.rfl⟩)
    obtain ⟨a₀,v₀,v₁,ga,fa,fa',lt⟩ :=
      on F f f' xf nf nf' (tw.labelTower_step Z real hx hsk succEq kn kn')
    have eq := unique_edge d.projection ga (back k sk a a' hk hsk succ ka ka')
    subst a₀
    rw [unique_edge (values n hn f nf) fa av, unique_edge (values n' hn' f' nf') fa' av'] at lt
    exact lt
  obtainₛ image,imageLaw := ⟪ranₛ(D)⟫ using I
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨v,_,ov⟩ := descend.2.2 o ow
  obtain ⟨u,hu,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨v,(imageLaw v).mpr ⟨o,ov⟩⟩
  obtain ⟨k,ku⟩ := (imageLaw u).mp hu
  have hk := descend.input_mem_of_pairMember ku
  obtain ⟨sk,succ,hsk⟩ := real.1.1.2 k hk
  obtain ⟨u',_,sku'⟩ := descend.2.2 sk hsk
  exact minimal u' ((imageLaw u').mpr ⟨sk,sku'⟩) (drops k sk u u' hk hsk succ ku sku')

/-- Completeness holds on any index set that injects into the original
index set. Unused indices are filled with one fixed large set. -/
theorem CompleteOn.of_index_injection (Z : M.Models ZF)
    {J T μ X f : M.Domain}
    (large : M.mem X μ) (complete : CompleteOn (M := M) T μ)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f J T) :
    CompleteOn (M := M) J μ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  intro G graph
  obtainₛ (point) F, fF, law := ⟪t ∈ T ↦ B ∈ μ |
    (∃ j ∈ J, rd_entry0_sat_l(j,t,f) ∧ rd_entry0_sat_l(j,B,G)) ∨
      ((∀ j ∈ J, ¬ rd_entry0_sat_l(j,t,f)) ∧ B = X)⟫ using I
  case value =>
    intro t ht
    by_cases hit : ∃ j, M.mem j J ∧ Rd_entry_d (M := M) j t f
    · obtain ⟨j,hj,jt⟩ := hit
      obtain ⟨B,hB,jB⟩ := graph.2.1 j hj
      refine ⟨B,hB,Or.inl ⟨j,hj,jt,jB⟩,?_⟩
      rintro C (⟨k,_,kt,kC⟩ | ⟨miss,_⟩)
      · obtain rfl := inj.2 j k t jt kt
        exact unique_edge graph jB kC
      · exact (miss j hj jt).elim
    · refine ⟨X,large,Or.inr ⟨fun j hj jt => hit ⟨j,hj,jt⟩,rfl⟩,?_⟩
      rintro C (⟨j,hj,jt,_⟩ | ⟨_,eq⟩)
      · exact (hit ⟨j,hj,jt⟩).elim
      · exact eq.symm
  obtain ⟨L,hL,sub⟩ := complete F (fn0_of_function_l (ZF.modelsKP Z) fF)
  refine ⟨L,hL,?_⟩
  intro j B jB a ha
  have hj := (graph.bound_l jB).1
  obtain ⟨t,ht,jt⟩ := inj.1.2.2 j hj
  exact sub t B ((law t B).mpr ⟨ht,Or.inl ⟨j,hj,jt,jB⟩⟩) a ha

#print axioms exists_rejection_table
#print axioms CompleteOn.of_index_injection
#print axioms common_rejection_support
#print axioms rejection_support_table
#print axioms InternalRealTower.no_thread_through_rejection_support
end UltimateL.Sealing.Measure
