import UBBooleanChildChart
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate IndexedWalk / indexedWalk_m (w μ U E root z n P H endnode) in M using Z, Z.1, I :=
  ⟪Fn0_d(n,μ,P) ∧ ∃ m ∈ w, KP.succ0_sat_l(m,n) ∧ Fn0_d(m,U,H) ∧
    rd_entry0_sat_l(z,root,H) ∧ rd_entry0_sat_l(n,endnode,H) ∧
    ∀ i ∈ n, ∀ j ∈ m, KP.succ0_sat_l(j,i) →
      ∀ p q k, rd_entry0_sat_l(i,p,H) → rd_entry0_sat_l(j,q,H) → rd_entry0_sat_l(i,k,P) →
        ChildIndex(U,E,p,q,k)⟫

set_predicate ReachCode / reachCode_m (w μ U E root z P q) in M using Z, Z.1, I :=
  ⟪∃ n ∈ w, ∃ H, IndexedWalk(w,μ,U,E,root,z,n,P,H,q)⟫

include Z in
theorem indexed_walk_unique {w μ κ U E root z n P H H' p q : M.Domain}
    (hw : M.IsOmega w) (ze : ∀ t, ¬ M.mem t z) (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ)
    (a : IndexedWalk Z w μ U E root z n P H p)
    (b : IndexedWalk Z w μ U E root z n P H' q) : p=q := by
  obtain ⟨pf,m,mw,suc,hf,zr,np,ar⟩ := a
  obtain ⟨_,m',m'w,suc',hf',zr',nq,br⟩ := b
  obtain rfl := Structure.SuccessorOf.eq Z.1 suc suc'
  classical
  obtainₛ D,dd := ⟪i ∈ m | ∃ a b, rd_entry0_sat_l(i,a,H) ∧ rd_entry0_sat_l(i,b,H') ∧
    ¬ (a = b)⟫
  by_cases ne : ∃ i, M.mem i D
  · obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ne
    obtain ⟨jm,a,b,ja,jb,neq⟩ := (dd j).mp jD
    have jω := (hw.isOrdinal K).transitive _ mw _ jm
    have zj : j≠z := fun eq => neq
      (((fn0_function_l K hf).1.2 j a root ja (eq.symm ▸ zr)).trans
        ((fn0_function_l K hf').1.2 j b root jb (eq.symm ▸ zr')).symm)
    obtain ⟨i,iw,sji⟩ := (Internal.omega_cases_eq_l K hw ze jω).resolve_left zj
    have ijn : M.mem i n := by
      rcases (suc j).mp jm with jn|eq
      · exact ((hw.isOrdinal K).mem ((hw.isOrdinal K).transitive m mw n suc.predecessor_mem)).transitive j jn i sji.predecessor_mem
      · exact (Z.1.eq_of_same_members j n eq) ▸ sji.predecessor_mem
    have im := (suc i).mpr (.inl ijn)
    obtain ⟨u,uu,iu⟩ := hf.2.1 i im
    obtain ⟨v,vv,iv⟩ := hf'.2.1 i im
    have uv : u=v := Classical.byContradiction fun bad =>
      min i ((dd i).mpr ⟨im,u,v,iu,iv,bad⟩) sji.predecessor_mem
    subst v
    obtain ⟨k,kμ,ik⟩ := pf.2.1 i ijn
    exact (neq (((child_index_laws Z oκ uκ (ar i ijn j jm sji u a k iu ja ik)
      (br i ijn j jm sji u b k iv jb ik)).1.mpr rfl))).elim
  · exact Classical.byContradiction fun neq=>ne ⟨n,(dd n).mpr ⟨suc.predecessor_mem,p,q,np,nq,neq⟩⟩

include Z in
theorem reach_code_unique {w μ κ U E root z P p q : M.Domain}
    (hw : M.IsOmega w) (ze : ∀ t, ¬ M.mem t z) (oκ : M.IsOrdinal κ)
    (uκ : M.MemberSubset U κ) (a : ReachCode Z w μ U E root z P p)
    (b : ReachCode Z w μ U E root z P q) : p=q := by
  obtain ⟨n,nw,H,aw⟩ := a
  obtain ⟨m,mw,H',bw⟩ := b
  obtain rfl := (fn0_function_l K aw.1).2.1.eq Z.1 (fn0_function_l K bw.1).2.1
  exact indexed_walk_unique Z hw ze oκ uκ aw bw

#print axioms indexed_walk_unique
#print axioms reach_code_unique
end UltimateL.HODSeat.UBScaleSource
