import UltimateL_WoodinSTKMEdges

/-! A square of side n stores n paired-real/witness prefixes of
length n. A realization also stores a true finite chain of branches.
Before taking the next square we may change the entire realization
provided its old n-by-n observations remain fixed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}

set_predicate GhKMSquare / ghKMSquare_m (Q h n s) in M :=
  ⟪∀ i d b, rd_entry0_sat_l(i,d,s) → rd_entry0_sat_l(i,b,h) → Fn0_d(n,Q,d) ∧ d ⊆ b⟫

set_predicate GhKMHistory / ghKMHistory_m (X Y h n x) in M :=
  ⟪(∀ i j b c, Formula.satisfies_isSuccessor_iff(j,i) → rd_entry0_sat_l(i,b,h) →
     rd_entry0_sat_l(j,c,h) → GhKMMeet(X,Y,b,c)) ∧
    ∀ i b, Formula.satisfies_isSuccessor_iff(n,i) → rd_entry0_sat_l(i,b,h) →
     rd_entry0_sat_l(b,x,Y)⟫

set_predicate GhKMEnd / ghKMEnd_m (w Q H B X Y f s a) in M :=
  ⟪∃ n ∈ w, Fn0_d(n,H,s) ∧ ∃ x h, rd_entry0_sat_l(x,a,f) ∧ Fn0_d(n,B,h) ∧
    GhKMHistory(X,Y,h,n,x) ∧ GhKMSquare(Q,h,n,s)⟫

set_predicate GhKMExt / ghKMExt_m (s t) in M :=
  ⟪∀ i d e, rd_entry0_sat_l(i,d,s) → rd_entry0_sat_l(i,e,t) → d ⊆ e⟫

set_predicate GhKMNext / ghKMNext_m (w H s t) in M :=
  ⟪GhKMExt(s,t) ∧ ∃ n m, n ∈ w ∧ m ∈ w ∧ Formula.satisfies_isSuccessor_iff(m,n) ∧
    Fn0_d(n,H,s) ∧ Fn0_d(m,H,t)⟫

theorem gh_km_square (edges : GhKMEdges Z w R Q B X Y f α)
    (space : Fseq_space_d J w Q H) (nw : M.mem n w) (hf : Fn0_d n B h) :
    ∃ s, Fn0_d n H s ∧ GhKMSquare (M:=M) Q h n s := by
  obtainₛ (point) s,fn,read := ⟪i ∈ n ↦ d ∈ H | Fn0_d(n,Q,d) ∧
    ∃ b, rd_entry0_sat_l(i,b,h) ∧ d ⊆ b⟫ using J
  case value =>
    intro i hi
    obtain ⟨b,hb,ib⟩ := hf.2.1 i hi
    have bf := fn0_function_l K (edges.letters b hb)
    obtain ⟨d,df,cut,_⟩ := ds_prefix_l J Z edges.omega bf nw
    have db := (ds_restrict_iff_l J df bf.1).mp cut
    refine ⟨d,(space d).mpr ⟨n,nw,df⟩,⟨fn0_of_function_l K df,b,ib,db⟩,?_⟩
    rintro e ⟨ef,c,ic,ec⟩
    obtain rfl := (fn0_function_l K hf).1.2 i b c ib ic
    exact cut.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K ef) bf.1).mpr ec)
  refine ⟨s,fn0_of_function_l K fn,?_⟩
  intro i d b is' ib
  obtain ⟨_,df,c,ic,dc⟩ := (read i d).mp is'
  obtain rfl := (fn0_function_l K hf).1.2 i c b ic ib
  exact ⟨df,dc⟩

/-- Realize the *old* square at a larger last rank b. Append a
new terminal of rank a<b, then truncate *that* realization at n+1.
Neither the old terminal nor a fixed choice of all realizations
is required to extend. -/
theorem gh_km_extend (edges : GhKMEdges Z w R Q B X Y f α)
    (space : Fseq_space_d J w Q H) (ha : M.mem a α) (ab : M.mem a b)
    (high : GhKMEnd (M:=M) w Q H B X Y f s b) :
    ∃ t, GhKMEnd (M:=M) w Q H B X Y f t a ∧ GhKMNext (M:=M) w H s t := by
  obtain ⟨n,nw,sf,x,h,xb,hf,hist,sq⟩ := high
  obtain ⟨y,_,ya⟩ := edges.onto a ha
  obtain ⟨v,vb,vx,vy⟩ := edges.realize x y b a xb ya ab
  obtain ⟨m,step,mw⟩ := edges.omega.1.2 n nw
  have on' := (edges.omega.isOrdinal K).mem nw
  obtain ⟨k,kf,read⟩ := Combinatorics.tr_append_l J K on' step (fn0_function_l K hf) vb
  have next : GhKMHistory (M:=M) X Y k m y := by
    constructor
    · intro i j u r ij iu jr
      rcases (read i u).mp iu with old|⟨rfl,_⟩
      · rcases (read j r).mp jr with had|⟨rfl,rfl⟩
        · exact hist.1 i j u r ij old had
        exact ⟨x,hist.2 i u ij old,vx⟩
      obtain rfl := Structure.SuccessorOf.eq Z.1 ij step
      exact (KP.mem_irrefl_d K j (kf.input_mem_of_pairMember jr)).elim
    intro i u im iu
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 on' step im
    exact kf.1.2 n v u ((read n v).mpr (.inr ⟨rfl,rfl⟩)) iu ▸ vy
  obtain ⟨t,tf,ts⟩ := gh_km_square Z edges space mw (fn0_of_function_l K kf)
  refine ⟨t,⟨m,mw,tf,y,k,ya,fn0_of_function_l K kf,next,ts⟩,?_,n,m,nw,mw,step,sf,tf⟩
  intro i d e id' ie
  obtain ⟨u,ub,iu⟩ := hf.2.1 i (sf.bound_l id').1
  obtain ⟨df,du⟩ := sq i d u id' iu
  obtain ⟨ef,eu⟩ := ts i e u ie ((read i u).mpr (.inl iu))
  exact gh_word_cut Z df ef (fn0_function_l K (edges.letters u ub)).1 du eu
    (fun r h => (step r).mpr (.inl h))

#print axioms gh_km_square
#print axioms gh_km_extend
end UltimateL.Intro.RankMarker
