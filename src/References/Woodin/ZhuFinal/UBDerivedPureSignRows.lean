import UBDerivedPrikryCapture
import ColumnPrikryFormula
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpPureSign / vp_pure_sign_m (w F X U P L b τ t x) in M using Z,Z.1,J :=
  ⟪∃ V p a,MathiasTree(w,F,X,U,t,V) ∧ kpair0_sat_l(p,t,V) ∧ p ∈ P ∧
    Check_d(b,x,a) ∧ Mem_force_d(P,L,P,p,a,τ)⟫

include Z in
theorem vp_same_stem_compatible {w F X U P L p q t C D : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (pp : KPair_d M p t C) (qp : KPair_d M q t D)
    (ct : MathiasTree Z w F X U t C) (dt : MathiasTree Z w F X U t D) :
    ∃ r,Below_d M P L P r p ∧ Below_d M P L P r q := by
  obtain ⟨V,vt,vc,vd⟩ := mathias_intersection Z ult ct dt (fun _ h=>h) ct.2.1
  obtain ⟨r,rp⟩ := J.total t V
  have rP := (pc r).mpr ⟨t,V,rp,vt⟩
  have pP := (pc p).mpr ⟨t,C,pp,ct⟩
  have qP := (pc q).mpr ⟨t,D,qp,dt⟩
  exact ⟨r,⟨rP,fun eq=>KP.mem_irrefl_d K P (eq ▸ rP),
      (order r p).mpr ⟨rP,pP,t,V,t,C,rp,pp,fun _ h=>h,vc⟩⟩,
    ⟨rP,fun eq=>KP.mem_irrefl_d K P (eq ▸ rP),
      (order r q).mpr ⟨rP,qP,t,V,t,D,rp,qp,fun _ h=>h,vd⟩⟩⟩

include Z in
theorem vp_pure_sign_decides {w F X U P L b τ t C x a : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (O : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bp : M.mem b P) (nt : Name_d M P τ) (ck : Check_d M b x a) :
    ∃ V p,MathiasTree Z w F X U t V ∧ M.MemberSubset V C ∧ KPair_d M p t V ∧
      (VpPureSign Z w F X U P L b τ t x → Mem_force_d M P L P p a τ) ∧
      (¬VpPureSign Z w F X U P L b τ t x → PrikryNegMem (M:=M) P L p a τ) := by
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  let ρ : Env M 2 := ⟨fun j=>[a,τ].get j,fun _=>τ⟩
  obtain ⟨a',ca,an,_⟩ := zf_check_l M Z bp x
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b x a a' ck ca
  have names (j : Fin 2) : Name_d M P (ρ.bound j) := Fin.cases an (fun j=>by have e : j=(0:Fin 1) := Subsingleton.elim _ _; subst j; exact nt) j
  obtain ⟨V,p,vt,vc,pv,h⟩ := prikry_formula_pure Z hw space ult O ct pc order φ ⟨rfl,rfl⟩ ρ names
  have pP := (pc p).mpr ⟨t,V,pv,vt⟩
  refine ⟨V,p,vt,vc,pv,?_,?_⟩
  · intro pos
    rcases h with pos'|neg
    · exact (forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mp pos'
    · obtain ⟨D,q,c,dt,qt,qP,cc,fq⟩ := pos
      obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b x a c ca cc
      obtain ⟨r,rp,rq⟩ := vp_same_stem_compatible Z ult pc order pv qt vt dt
      have f := (regular_mem_l O a τ).1 q r qP rq fq
      exact (((forces_neg_l Z.1 φ ρ p).mp neg) r rp ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ r).mpr f)).elim
  · intro np
    rcases h with pos|neg
    · exact (np ⟨V,p,a,vt,pv,pP,ca,(forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mp pos⟩).elim
    · exact (prikry_negmem_iff Z).mpr (fun q qp hq=>((forces_neg_l Z.1 φ ρ p).mp neg) q qp ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ q).mpr hq))

include Z in
theorem vp_pure_sign_rows (w F X U P L b τ R : M.Domain) :
    ∃ H,∀ t x,Rd_entry_d t x H ↔ M.mem t F ∧ M.mem x R ∧ VpPureSign Z w F X U P L b τ t x := by
  obtainₛ A,ar := ⟪F ∪ R⟫
  obtainₛ H,hr,read := ⟪t,x ∈ A | t ∈ F ∧ x ∈ R ∧ VpPureSign(w,F,X,U,P,L,b,τ,t,x)⟫ using J
  exact ⟨H,fun t x=>⟨fun h=>((read t x).mp h).2.2,fun h=>(read t x).mpr ⟨(ar t).mpr (.inl h.1),(ar x).mpr (.inr h.2.1),h⟩⟩⟩

#print axioms vp_same_stem_compatible
#print axioms vp_pure_sign_decides
#print axioms vp_pure_sign_rows
end UltimateL.HODSeat.RelativeDegree.Vopenka
