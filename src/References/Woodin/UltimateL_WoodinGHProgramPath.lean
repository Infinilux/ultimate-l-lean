import UltimateL_WoodinGHSliceReads

/-! A finite accepting path read backwards, with its vertices stored as the rows of one real. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)

set_predicate GhRunEdge / ghRunEdge_m (w R N E s i) in M using Z, J, Z.1 :=
  ⟪∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ u ∈ R, ∃ v ∈ R, GhUnpack(w,N,s,j,u) ∧ GhUnpack(w,N,s,i,v) ∧ rd_entry0_sat_l(u,v,E)⟫

set_predicate GhRunBase / ghRunBase_m (w R N D z s y) in M using Z, J, Z.1 :=
  ⟪∃ v ∈ R, GhUnpack(w,N,s,z,v) ∧ rd_entry0_sat_l(v,y,D)⟫

set_predicate GhFiniteRun / ghFiniteRun_m (w R N D E z p y) in M using Z, J, Z.1 :=
  ⟪∃ s ∈ R, ∃ n ∈ w, GhUnpack(w,N,s,n,p) ∧ GhRunBase(w,R,N,D,z,s,y) ∧
    ∀ i ∈ n, GhRunEdge(w,R,N,E,s,i)⟫

include real np in
theorem gh_set_row (sr : M.mem s R) (mw : M.mem m w) (pr : M.mem p R) :
    ∃ t, M.mem t R ∧ GhUnpack Z w N t m p ∧
      ∀ i, M.mem i w → i ≠ m → ∀ v, M.mem v R → GhUnpack Z w N s i v → GhUnpack Z w N t i v := by
  obtainₛ (point) f,ff,read := ⟪i ∈ w ↦ v ∈ R | v ∈ R ∧
    ((GhEqual(i,m) ∧ GhEqual(v,p)) ∨ (¬ GhEqual(i,m) ∧ GhUnpack(w,N,s,i,v)))⟫ using J
  case total =>
    intro i iw
    by_cases eq : i = m
    · exact ⟨p,pr,.inl ⟨eq,rfl⟩⟩
    obtain ⟨v,vr,hit⟩ := gh_row_real Z real np sr iw
    exact ⟨v,vr,.inr ⟨eq,hit⟩⟩
  case unique =>
    rintro i _ v u ⟨vr,⟨hv,rfl⟩|⟨hv,get⟩⟩ ⟨ur,⟨hu,rfl⟩|⟨hu,row⟩⟩
    · rfl
    · exact (hu hv).elim
    · exact (hv hu).elim
    exact gh_unpack_unique Z real vr ur get row
  obtain ⟨t,tf,flat⟩ := real_sequence_flatten Z real np (fn0_of_function_l K ff)
  exact ⟨t,(real.2 t).mpr (fn0_function_l K tf),flat m p ((read m p).mpr
    ⟨mw,pr,.inl ⟨rfl,rfl⟩⟩),fun i iw ne v vr h => flat i v
      ((read i v).mpr ⟨iw,vr,.inr ⟨ne,h⟩⟩)⟩

include real zero in
theorem gh_run_cases (pr : M.mem p R) (hit : GhFiniteRun Z w R N D E z p y) :
    Rd_entry_d p y D ∨ ∃ q, M.mem q R ∧ Rd_entry_d p q E ∧ GhFiniteRun Z w R N D E z q y := by
  obtain ⟨s,sr,n,nw,top,base,edges⟩ := hit
  rcases Internal.omega_cases_l K real.1 nw with empty|⟨i,iw,step⟩
  · obtain rfl : n = z := Z.1.eq_of_same_members _ _ fun d => iff_of_false (empty d) (zero d)
    obtain ⟨v,vr,row,vy⟩ := base
    obtain rfl := gh_unpack_unique Z real pr vr top row
    exact .inl vy
  obtain ⟨j,_,suc,u,ur,v,vr,uj,vi,uv⟩ := edges i step.predecessor_mem
  obtain rfl : n = j := Z.1.eq_of_same_members _ _ fun t => (step t).trans (suc t).symm
  obtain rfl := gh_unpack_unique Z real pr ur top uj
  exact .inr ⟨v,vr,uv,s,sr,i,iw,vi,base,fun k ki => edges k ((step k).mpr (.inl ki))⟩

#print axioms gh_set_row
#print axioms gh_run_cases
end UltimateL.Intro.RankMarker
