import ColumnVpPrikryVoteOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_counted_vote_decides {w F X U P L b τ t C α Y E : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (O : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bp : M.mem b P) (nt : Name_d M P τ)
    (ef : M.IsSetFunctionFromTo J E w α) (eo : M.IsSetSurjectiveOnto J E w α)
    (vote : PrikryPureVoteSet Z w F X U P L b τ t C α Y) :
    ∃ V p,MathiasTree Z w F X U t V∧M.MemberSubset V C∧KPair_d M p t V∧
      PrikryBitsDecided (M:=M) α P L b τ p Y := by
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z F
  obtainₛ D,du := ⟪w∪B⟫
  obtainₛ G,_gr,read := ⟪n,V∈D | ∃i∈α,rd_entry0_sat_l(n,i,E) ∧
    PrikryBitTree(w,F,X,U,P,L,b,τ,t,C,i,V)⟫ using J
  have total n (nw : M.mem n w) : ∃ V,M.mem V B∧Rd_entry_d n V G := by
    obtain ⟨i,ia,ni⟩ := ef.2.2 n nw
    obtain ⟨a,check,an,_⟩ := zf_check_l M Z bp i
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    let ρ : Env M 2 := ⟨fun j=>[a,τ].get j,fun _=>τ⟩
    have names (j : Fin 2) : Name_d M P (ρ.bound j) := Fin.cases an (fun j=>by
      have e:j=(0:Fin 1):=Subsingleton.elim _ _; subst j; exact nt) j
    obtain ⟨V,p,vt,vc,pv,h⟩ := prikry_formula_pure Z hw space ult O ct pc order φ ⟨rfl,rfl⟩ ρ names
    have vb := (pow V).mpr (fun s sv=>(vt.2.2.1 s sv).1)
    have h' : Mem_force_d M P L P p a τ ∨ PrikryNegMem (M:=M) P L p a τ := by
      rcases h with h|h
      · exact .inl ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mp h)
      · exact .inr ((prikry_negmem_iff Z).mpr (fun q qp hq=>
          ((forces_neg_l Z.1 φ ρ p).mp h) q qp ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ q).mpr hq)))
    exact ⟨V,vb,(read n V).mpr ⟨(du n).mpr (.inl nw),(du V).mpr (.inr vb),i,ia,ni,vt,vc,p,a,pv,check,h'⟩⟩
  obtain ⟨g,gf,pick⟩ := dc_uniformize_l Z hw dc total
  have trees n V (nv : Rd_entry_d n V g) : MathiasTree Z w F X U t V := by
    obtain ⟨_,_,i,ia,ni,vt,_⟩ := (read n V).mp (pick n V nv)
    exact vt
  obtain ⟨V,vt,sub⟩ := prikry_countable_tree_intersection Z hw space ult cc (fn0_function_l K gf) trees
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨V0,vb,ov⟩ := gf.2.1 o ow
  obtain ⟨_,_,_,_,_,_,v0c,_⟩ := (read o V0).mp (pick o V0 ov)
  have vc : M.MemberSubset V C := fun s sv=>v0c s (sub o V0 ov s sv)
  obtain ⟨p,pv⟩ := J.total t V
  have pp := (pc p).mpr ⟨t,V,pv,vt⟩
  refine ⟨V,p,vt,vc,pv,fun i iy=>((vote i).mp iy).1,?_⟩
  intro i ia a check
  obtain ⟨n,nw,ni⟩ := eo i ia
  obtain ⟨W,wb,nW⟩ := gf.2.1 n nw
  obtain ⟨_,_,j,ja,nj,wt,wc,q,a',qw,check',bit⟩ := (read n W).mp (pick n W nW)
  obtain rfl := ef.1.2 n i j ni nj
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b i a a' check check'
  have qp := (pc q).mpr ⟨t,W,qw,wt⟩
  have pq : Below_d M P L P p q := ⟨pp,fun eq=>KP.mem_irrefl_d K P (eq ▸ pp),
    (order p q).mpr ⟨pp,qp,t,V,t,W,pv,qw,fun _ h=>h,sub n W nW⟩⟩
  have reg := regular_mem_l O a τ
  rcases bit with pos|neg
  · have pos' := reg.1 q p qp pq pos
    have iy : M.mem i Y := (vote i).mpr ⟨ia,W,wt,wc,q,a,qw,check,pos⟩
    exact ⟨fun _=>pos',fun no=>(no iy).elim⟩
  · have neg' := (regular_neg_l O reg.1).1 q p qp pq ((prikry_negmem_iff Z).mp neg)
    exact ⟨fun iy=>(prikry_pure_vote_neg_impossible Z ult O pc order wt qw check neg ((vote i).mp iy).2).elim,
      fun _=>(prikry_negmem_iff Z).mpr neg'⟩

#print axioms prikry_counted_vote_decides
end UltimateL.RouteCol
