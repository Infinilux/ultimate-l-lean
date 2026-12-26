import ColumnPrikryCountableIntersection
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryNegMem / prikryNegMem_m (P L p a τ) in M :=
  ⟪∀ q ∈ P,rd_entry0_sat_l(q,p,L) → ¬ Mem_force_d(P,L,P,q,a,τ)⟫
set_predicate PrikryBitTree / prikryBitTree_m (w F X U P L b τ t C i V) in M using Z,Z.1,J :=
  ⟪MathiasTree(w,F,X,U,t,V) ∧ V ⊆ C ∧ ∃ p a,kpair0_sat_l(p,t,V) ∧ Check_d(b,i,a) ∧
    (Mem_force_d(P,L,P,p,a,τ) ∨ PrikryNegMem(P,L,p,a,τ))⟫
set_predicate PrikryBitsDecided / prikryBitsDecided_m (w P L b τ p A) in M :=
  ⟪A ⊆ w ∧ ∀ i ∈ w,∀ a,Check_d(b,i,a) →
     (i ∈ A → Mem_force_d(P,L,P,p,a,τ)) ∧ (i ∉ A → PrikryNegMem(P,L,p,a,τ))⟫

include Z in
theorem prikry_negmem_iff {P L p a τ : M.Domain} :
    PrikryNegMem (M:=M) P L p a τ ↔ Neg_d M P L P (fun q=>Mem_force_d M P L P q a τ) p := by
  exact ⟨fun h q qp=>h q qp.1 qp.2.2,
    fun h q qp qr=>h q ⟨qp,fun e=>KP.mem_irrefl_d K P (e ▸ qp),qr⟩⟩

include Z in
theorem prikry_all_bits_pure {w F X U P L b τ t C : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (O : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bp : M.mem b P) (nt : Name_d M P τ) :
    ∃ V p A,MathiasTree Z w F X U t V ∧ M.MemberSubset V C ∧ KPair_d M p t V ∧
      PrikryBitsDecided (M:=M) w P L b τ p A := by
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z F
  obtainₛ D,du := ⟪w ∪ B⟫
  obtainₛ G,_gr,read := ⟪i,V ∈ D | PrikryBitTree(w,F,X,U,P,L,b,τ,t,C,i,V)⟫ using J
  have total i (iw : M.mem i w) : ∃ V,M.mem V B ∧ Rd_entry_d i V G := by
    obtain ⟨a,check,an,_⟩ := zf_check_l M Z bp i
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    let ρ : Env M 2 := ⟨fun j=>[a,τ].get j,fun _=>τ⟩
    have names (j : Fin 2) : Name_d M P (ρ.bound j) := Fin.cases an (fun j=>by have e : j=(0:Fin 1) := Subsingleton.elim _ _; subst j; exact nt) j
    obtain ⟨V,p,vt,vc,pv,h⟩ := prikry_formula_pure Z hw space ult O ct pc order φ ⟨rfl,rfl⟩ ρ names
    have vb := (pow V).mpr (fun s sv=>(vt.2.2.1 s sv).1)
    have h' : Mem_force_d M P L P p a τ ∨ PrikryNegMem (M:=M) P L p a τ := by
      rcases h with h|h
      · exact .inl ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mp h)
      · exact .inr ((prikry_negmem_iff Z).mpr (fun q qp hq=>
          ((forces_neg_l Z.1 φ ρ p).mp h) q qp ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ q).mpr hq)))
    exact ⟨V,vb,(read i V).mpr ⟨(du i).mpr (.inl iw),(du V).mpr (.inr vb),vt,vc,p,a,pv,check,h'⟩⟩
  obtain ⟨g,gf,pick⟩ := dc_uniformize_l Z hw dc total
  have trees i V (iv : Rd_entry_d i V g) := ((read i V).mp (pick i V iv)).2.2.1
  obtain ⟨V,vt,sub⟩ := prikry_countable_tree_intersection Z hw space ult cc (fn0_function_l K gf) trees
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨V0,vb,ov⟩ := gf.2.1 o ow
  have vc : M.MemberSubset V C := fun s sv=>((read o V0).mp (pick o V0 ov)).2.2.2.1 s (sub o V0 ov s sv)
  obtain ⟨p,pv⟩ := J.total t V
  have pp := (pc p).mpr ⟨t,V,pv,vt⟩
  obtainₛ A,ar := ⟪i ∈ w | ∃ a,Check_d(b,i,a) ∧ Mem_force_d(P,L,P,p,a,τ)⟫
  refine ⟨V,p,A,vt,vc,pv,fun i ia=>((ar i).mp ia).1,?_⟩
  intro i iw a check
  obtain ⟨W,wb,iw'⟩ := gf.2.1 i iw
  obtain ⟨wt,wc,q,a',qw,check',bit⟩ := ((read i W).mp (pick i W iw')).2.2
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b i a a' check check'
  have qp := (pc q).mpr ⟨t,W,qw,wt⟩
  have pq : Below_d M P L P p q := ⟨pp,fun eq=>KP.mem_irrefl_d K P (eq ▸ pp),
    (order p q).mpr ⟨pp,qp,t,V,t,W,pv,qw,fun _ h=>h,sub i W iw'⟩⟩
  have reg := regular_mem_l O a τ
  rcases bit with pos|neg
  · have pos' := reg.1 q p qp pq pos
    exact ⟨fun _=>pos',fun no=>(no ((ar i).mpr ⟨iw,a,check,pos'⟩)).elim⟩
  · have neg' := (regular_neg_l O reg.1).1 q p qp pq ((prikry_negmem_iff Z).mp neg)
    exact ⟨fun ia=>by
      obtain ⟨_,a',check',pos⟩ := (ar i).mp ia
      obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b i a a' check check'
      exact (neg' p (below_refl_l O pp pq.2.1) pos).elim,
      fun _=>(prikry_negmem_iff Z).mpr neg'⟩
#print axioms prikry_all_bits_pure
end UltimateL.RouteCol
