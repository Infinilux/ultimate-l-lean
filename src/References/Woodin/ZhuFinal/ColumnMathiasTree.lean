import ColumnMathiasRankFixed
import UBOrdinalGameArena
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate TreeSons / treeSons_m (w F X C s A) in M using Z, Z.1, J :=
  ⟪∀ x, x ∈ A ↔ x ∈ X ∧ ∃ v ∈ C,v ∈ F ∧ fseq_end_sat_l(w,v,s,x)⟫

set_predicate MathiasTree / mathiasTree_m (w F X U t C) in M using Z, Z.1, J :=
  ⟪t ∈ F ∧ t ∈ C ∧
    (∀ s ∈ C,s ∈ F ∧ (s ⊆ t ∨ t ⊆ s)) ∧
    (∀ s ∈ C,∀ q ∈ F,q ⊆ s → q ∈ C) ∧
    (∀ s ∈ C,t ⊆ s → ∃ A ∈ U,TreeSons(w,F,X,C,s,A))⟫

include Z in
theorem mathias_next_graph {w F X : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F) :
    ∃ E,∀ t x s,ChoiceNext E t x s ↔
      M.mem t F ∧ M.mem x X ∧ M.mem s F ∧ Fseq_end_d J w s t x := by
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct Z J F X
  obtainₛ (point) E,ef,er := ⟪p ∈ P ↦ s ∈ F | ∃ t ∈ F,∃ x ∈ X,kpair0_sat_l(p,t,x) ∧ fseq_end_sat_l(w,s,t,x)⟫ using J
  case value =>
    intro p pp
    obtain ⟨t,tf,x,xx,px⟩ := (pr p).mp pp
    obtain ⟨n,nw,ts⟩ := (space t).mp tf
    obtain ⟨s,sf,next⟩ := arena_move_exists Z hw space nw ts xx
    refine ⟨s,sf,⟨t,tf,x,xx,px,next⟩,?_⟩
    rintro u ⟨t',tf',x',xx',px',next'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px px'
    exact fseq_end_rebuild_l J Z.1 next next'
  refine ⟨E,fun t x s=>⟨?_,?_⟩⟩
  · rintro ⟨p,px,ps⟩
    obtain ⟨pp,t',tf,x',xx,px',next⟩ := (er p s).mp ps
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px px'
    exact ⟨tf,xx,ef.output_mem_of_pairMember ps,next⟩
  · rintro ⟨tf,xx,sf,next⟩
    obtain ⟨p,px⟩ := J.total t x
    exact ⟨p,px,(er p s).mpr ⟨(pr p).mpr ⟨t,tf,x,xx,px⟩,t,tf,x,xx,px,next⟩⟩

include Z in
theorem word_prefix_comparable {w F X s t v : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F)
    (sF : M.mem s F) (tF : M.mem t F) (vF : M.mem v F)
    (sv : M.MemberSubset s v) (tv : M.MemberSubset t v) :
    M.MemberSubset s t ∨ M.MemberSubset t s := by
  obtain ⟨n,nw,sf⟩ := (space s).mp sF
  obtain ⟨m,mw,tf⟩ := (space t).mp tF
  obtain ⟨_,_,vf⟩ := (space v).mp vF
  exact ds_prefix_compare_l J Z.1 (hw.isOrdinal K) nw mw sf tf vf.1 sv tv

include Z in
theorem snoc_prefix_le {w X F t s q v : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (tF : M.mem t F) (sF : M.mem s F) (vF : M.mem v F)
    (end' : Fseq_end_d J w v s q) (tv : M.MemberSubset t v) :
    M.MemberSubset t s ∨ t=v := by
  obtain ⟨n,nw,tf⟩ := (space t).mp tF
  obtain ⟨m,mw,sf⟩ := (space s).mp sF
  obtain ⟨a,aw,vf⟩ := (space v).mp vF
  obtain ⟨a',m',d⟩ := end'
  have ea := d.source.2.2.2.eq Z.1 vf.2.1
  subst a'
  have em := d.prefix_sequence.2.2.2.eq Z.1 sf.2.1
  subst m'
  have na : M.MemberSubset n a := by
    intro x xn
    obtain ⟨y,_,xy⟩ := tf.2.2 x xn
    obtain ⟨p,pair,pt⟩ := xy
    exact vf.input_mem_of_pairMember ⟨p,pair,tv p pt⟩
  have res : M.IsRestrictionOf J t v n := (ds_restrict_iff_l J tf vf.1).mpr tv
  have sen : M.MemberSubset s v := (show Fseq_end_d J w v s q from ⟨a,m,d⟩).subset_l J
  have rs : M.IsRestrictionOf J s v m := (ds_restrict_iff_l J sf vf.1).mpr sen
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem aw) with eq|lt|gt
  · subst n
    refine .inr (Z.1.eq_of_same_members t v fun x=>⟨tv x,?_⟩)
    intro xv
    obtain ⟨i,y,p⟩ := vf.1.1 x xv
    obtain ⟨z,_zz,iz⟩ := tf.2.2 i (vf.input_mem_of_pairMember ⟨x,p,xv⟩)
    obtain ⟨r,rp,rt⟩ := iz
    obtain rfl := vf.1.2 i y z ⟨x,p,xv⟩ ⟨r,rp,tv r rt⟩
    exact kpair_unique_l M Z.1 rp p ▸ rt
  · have nm : M.MemberSubset n m := by
      rcases (d.length_successor n).mp lt with nm|eq
      · exact (hw.isOrdinal K).mem mw |>.transitive n nm
      · have em := Z.1.eq_of_same_members n m eq
        exact em ▸ fun _ b=>b
    exact .inl (ds_prefix_mono_l J tf sf.1 res rs nm)
  · exact (KP.mem_irrefl_d K a (na a gt)).elim


include Z in
theorem mathias_whole_tree {w F X U t : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U) (tf : M.mem t F) :
    ∃ C,MathiasTree Z w F X U t C := by
  obtainₛ C,cr := ⟪s ∈ F | s ⊆ t ∨ t ⊆ s⟫
  refine ⟨C,tf,(cr t).mpr ⟨tf,.inl (fun _ h=>h)⟩,fun s sc=>(cr s).mp sc,?_,?_⟩
  · intro s sc q qf qs
    obtain ⟨sf,comp⟩ := (cr s).mp sc
    refine (cr q).mpr ⟨qf,?_⟩
    exact comp.elim (fun st=>.inl (fun z zq=>st z (qs z zq))) (fun ts=>word_prefix_comparable Z hw space qf tf sf qs ts)
  · intro s sc ts
    refine ⟨X,ult.1.2.1,fun x=>⟨?_,fun h=>h.1⟩⟩
    intro xx
    obtain ⟨n,nw,sf⟩ := (space s).mp ((cr s).mp sc).1
    obtain ⟨v,vF,e⟩ := arena_move_exists Z hw space nw sf xx
    exact ⟨xx,v,(cr v).mpr ⟨vF,.inr (fun z zt=>e.subset_l J z (ts z zt))⟩,vF,e⟩

include Z in
theorem mathias_intersection {w F X U t u C D : M.Domain} (ult : Maximal_d (ℳ:=M) X U)
    (one : MathiasTree Z w F X U t C) (two : MathiasTree Z w F X U u D)
    (tu : M.MemberSubset t u) (uc : M.mem u C) :
    ∃ V,MathiasTree Z w F X U u V ∧ M.MemberSubset V C ∧ M.MemberSubset V D := by
  obtainₛ V,vr := ⟪s ∈ C | s ∈ D⟫
  refine ⟨V,⟨two.1,(vr u).mpr ⟨uc,two.2.1⟩,fun s sv=>two.2.2.1 s ((vr s).mp sv).2,?_,?_⟩,
    fun s sv=>((vr s).mp sv).1,fun s sv=>((vr s).mp sv).2⟩
  · intro s sv q qf qs
    exact (vr q).mpr ⟨one.2.2.2.1 s ((vr s).mp sv).1 q qf qs,
      two.2.2.2.1 s ((vr s).mp sv).2 q qf qs⟩
  · intro s sv us
    obtain ⟨sc,sd⟩ := (vr s).mp sv
    obtain ⟨A,au,ar⟩ := one.2.2.2.2 s sc (fun x xt=>us x (tu x xt))
    obtain ⟨B,bu,br⟩ := two.2.2.2.2 s sd us
    obtainₛ K',kr := ⟪x ∈ X | ∃ v ∈ V,v ∈ F ∧ fseq_end_sat_l(w,v,s,x)⟫ using J
    have ku : M.mem K' U := by
      obtain ⟨W,wu,wa,wb⟩ := ult.1.2.2.2 A B au bu
      refine ult.1.2.2.1 W K' wu ?_ (fun x xk=>((kr x).mp xk).1)
      intro x xw
      obtain ⟨xx,v,vc,vf,ve⟩ := (ar x).mp (wa x xw)
      obtain ⟨_,u,ud,uf,ue⟩ := (br x).mp (wb x xw)
      obtain rfl := fseq_end_rebuild_l J Z.1 ve ue
      exact (kr x).mpr ⟨xx,v,(vr v).mpr ⟨vc,ud⟩,vf,ve⟩
    exact ⟨K',ku,kr⟩

#print axioms mathias_whole_tree
#print axioms mathias_intersection
#print axioms mathias_next_graph
#print axioms snoc_prefix_le
end UltimateL.RouteCol
