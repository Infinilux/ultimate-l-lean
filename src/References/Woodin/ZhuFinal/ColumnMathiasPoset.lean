import ColumnMathiasTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate MathiasCondition / mathiasCondition_m (w F X U p) in M using Z, Z.1, J :=
  ⟪∃ t C,kpair0_sat_l(p,t,C) ∧ MathiasTree(w,F,X,U,t,C)⟫

set_predicate MathiasOrder / mathiasOrder_m (p q) in M :=
  ⟪∃ t C s D,kpair0_sat_l(p,t,C) ∧ kpair0_sat_l(q,s,D) ∧ s ⊆ t ∧ C ⊆ D⟫

include Z in
theorem mathias_poset {w F X U : M.Domain} :
    ∃ P L,Cond_order_d M P L P ∧
      (∀ p,M.mem p P ↔ MathiasCondition Z w F X U p) ∧
      (∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q) := by
  obtain ⟨A,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z J F A
  obtainₛ P,pr := ⟪p ∈ D | MathiasCondition(w,F,X,U,p)⟫
  have cond p : M.mem p P ↔ MathiasCondition Z w F X U p := by
    constructor
    · exact fun pp=>((pr p).mp pp).2
    · rintro ⟨t,C,pair,tree⟩
      exact (pr p).mpr ⟨(prod p).mpr ⟨t,tree.1,C,(pow C).mpr (fun s sc=>(tree.2.2.1 s sc).1),pair⟩,
        t,C,pair,tree⟩
  obtainₛ L,lr,er := ⟪p,q ∈ P | MathiasOrder(p,q)⟫ using J
  refine ⟨P,L,⟨?_,?_,fun p pp pq=> (KP.mem_irrefl_d K P ((er p P).mp pq).2.1).elim⟩,cond,er⟩
  · intro p pp
    obtain ⟨t,C,pair,_⟩ := (cond p).mp pp
    exact (er p p).mpr ⟨pp,pp,t,C,t,C,pair,pair,fun _ h=>h,fun _ h=>h⟩
  · intro p q r pp qp rp pq qr
    obtain ⟨_,_,t,C,s,D,pair,qp',st,cd⟩ := (er p q).mp pq
    obtain ⟨_,_,s',D',u,A,qp'',pair',us,da⟩ := (er q r).mp qr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp' qp''
    exact (er p r).mpr ⟨pp,rp,t,C,u,A,pair,pair',fun x xu=>st x (us x xu),fun x xc=>da x (cd x xc)⟩

include Z in
theorem mathias_avoid_tree {w F X U E B Q H r t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (edges : ∀ t x s,ChoiceNext E t x s ↔ M.mem t F ∧ M.mem x X ∧ M.mem s F ∧ Fseq_end_d J w s t x)
    (rank : RankedULarge Z F X U E B Q H r) (tf : M.mem t F) (nt : ¬ M.mem t Q) :
    ∃ C,MathiasTree Z w F X U t C ∧
      ∀ s,M.mem s C → M.MemberSubset t s → ¬ M.mem s Q := by
  obtainₛ C,cr := ⟪s ∈ F | s ⊆ t ∨ (t ⊆ s ∧ ∀ q ∈ F,t ⊆ q → q ⊆ s → q ∉ Q)⟫
  have avoid s (sc : M.mem s C) (ts : M.MemberSubset t s) :
      ∀ q,M.mem q F → M.MemberSubset t q → M.MemberSubset q s → ¬ M.mem q Q := by
    intro q qF tq qs
    rcases ((cr s).mp sc).2 with st|h
    · have eq := Z.1.eq_of_same_members q t (fun x=>⟨fun xq=>st x (qs x xq),tq x⟩)
      exact eq.symm ▸ nt
    · exact h.2 q qF tq qs
  refine ⟨C,⟨tf,(cr t).mpr ⟨tf,.inl (fun _ h=>h)⟩,?_,?_,?_⟩,?_⟩
  · intro s sc
    exact ⟨((cr s).mp sc).1,((cr s).mp sc).2.imp id And.left⟩
  · intro s sc q qf qs
    obtain ⟨sf,comp⟩ := (cr s).mp sc
    refine (cr q).mpr ⟨qf,?_⟩
    rcases comp with st|⟨ts,h⟩
    · exact .inl (fun x xq=>st x (qs x xq))
    · rcases word_prefix_comparable Z hw space qf tf sf qs ts with qt|tq
      · exact .inl qt
      · exact .inr ⟨tq,fun u uf tu uq=>h u uf tu (fun z zu=>qs z (uq z zu))⟩
  · intro s sc ts
    have sf := ((cr s).mp sc).1
    have ns := avoid s sc ts s sf ts (fun _ h=>h)
    obtain ⟨A,au,ar⟩ := rank.outside s sf ns
    obtainₛ V,vr := ⟪x ∈ X | ∃ v ∈ C,v ∈ F ∧ fseq_end_sat_l(w,v,s,x)⟫ using J
    have vu := ult.1.2.2.1 A V au (fun x xa=>by
      have xx := ult.1.1 A au x xa
      obtain ⟨n,nw,sfn⟩ := (space s).mp sf
      obtain ⟨v,vf,ve⟩ := arena_move_exists Z hw space nw sfn xx
      have nv := ar x v xa vf ((edges s x v).mpr ⟨sf,xx,vf,ve⟩)
      have tv : M.MemberSubset t v := fun z zt=>ve.subset_l J z (ts z zt)
      have vc : M.mem v C := (cr v).mpr ⟨vf,.inr ⟨tv,fun q qf tq qv=>by
        rcases snoc_prefix_le Z hw space qf sf vf ve qv with qs|rfl
        · exact avoid s sc ts q qf tq qs
        · exact nv⟩⟩
      exact (vr x).mpr ⟨xx,v,vc,vf,ve⟩) (fun x xv=>((vr x).mp xv).1)
    exact ⟨V,vu,vr⟩
  · intro s sc ts
    exact avoid s sc ts s ((cr s).mp sc).1 ts (fun _ h=>h)

include Z in
theorem mathias_dense_rank_all {w F X U P L D : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (dense : Dense_set_d M P L P D) :
    ∃ E B Q H r,RankedULarge Z F X U E B Q H r ∧
      (∀ t x s,ChoiceNext E t x s ↔ M.mem t F ∧ M.mem x X ∧ M.mem s F ∧ Fseq_end_d J w s t x) ∧
      (∀ t,M.mem t B ↔ M.mem t F ∧ ∃ p,M.mem p D ∧ ∃ C,KPair_d M p t C ∧ MathiasTree Z w F X U t C) ∧
      (∀ t,M.mem t F → M.mem t Q) := by
  obtain ⟨E,er⟩ := mathias_next_graph Z hw space
  obtainₛ B,br := ⟪t ∈ F | ∃ p ∈ D,∃ C,kpair0_sat_l(p,t,C) ∧ MathiasTree(w,F,X,U,t,C)⟫
  obtain ⟨Q,H,r,rank⟩ := large_attractor_fixed_rank Z ult (fun t x s z ts tz=>
    fseq_end_rebuild_l J Z.1 ((er t x s).mp ts).2.2.2 ((er t x z).mp tz).2.2.2)
  refine ⟨E,B,Q,H,r,rank,er,br,?_⟩
  intro t tf
  apply Classical.byContradiction
  intro nt
  obtain ⟨C,tree,avoid⟩ := mathias_avoid_tree Z hw space ult er rank tf nt
  obtain ⟨p,pair⟩ := J.total t C
  have pp := (pc p).mpr ⟨t,C,pair,tree⟩
  obtain ⟨q,qp,qD⟩ := dense.2 p pp (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp))
  obtain ⟨_,_,u,V,t',C',qpair,ppair,tu,vc⟩ := (order q p).mp qp.2.2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ppair
  obtain ⟨u',V',qpair',qtree⟩ := (pc q).mp qp.1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qpair qpair'
  have ub := (br u).mpr ⟨qtree.1,q,qD,V,qpair,qtree⟩
  exact avoid u (vc u qtree.2.1) tu (rank.includesBad u qtree.1 ub)


include Z in
theorem mathias_reroot {w F X U t C u : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F) (tree : MathiasTree Z w F X U t C)
    (tu : M.MemberSubset t u) (uc : M.mem u C) :
    ∃ V,MathiasTree Z w F X U u V ∧ M.MemberSubset V C := by
  obtainₛ V,vr := ⟪s ∈ C | s ⊆ u ∨ u ⊆ s⟫
  have uf := (tree.2.2.1 u uc).1
  refine ⟨V,⟨uf,(vr u).mpr ⟨uc,.inl (fun _ h=>h)⟩,?_,?_,?_⟩,fun s sv=>((vr s).mp sv).1⟩
  · intro s sv
    exact ⟨(tree.2.2.1 s ((vr s).mp sv).1).1,((vr s).mp sv).2⟩
  · intro s sv q qf qs
    obtain ⟨sc,comp⟩ := (vr s).mp sv
    refine (vr q).mpr ⟨tree.2.2.2.1 s sc q qf qs,?_⟩
    exact comp.elim (fun su=>.inl (fun z zq=>su z (qs z zq))) (fun us=>
      word_prefix_comparable Z hw space qf uf (tree.2.2.1 s sc).1 qs us)
  · intro s sv us
    obtain ⟨sc,_⟩ := (vr s).mp sv
    obtain ⟨A,au,ar⟩ := tree.2.2.2.2 s sc (fun z zt=>us z (tu z zt))
    refine ⟨A,au,fun x=>(ar x).trans (and_congr Iff.rfl ?_)⟩
    refine ⟨?_,?_⟩
    · rintro ⟨v,vc,vf,ve⟩
      exact ⟨v,(vr v).mpr ⟨vc,.inr (fun z zu=>ve.subset_l J z (us z zu))⟩,vf,ve⟩
    · rintro ⟨v,vv,vf,ve⟩
      exact ⟨v,((vr v).mp vv).1,vf,ve⟩

#print axioms mathias_reroot
#print axioms mathias_poset
#print axioms mathias_avoid_tree
#print axioms mathias_dense_rank_all
end UltimateL.RouteCol
