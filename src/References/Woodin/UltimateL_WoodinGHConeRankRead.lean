import UltimateL_WoodinGHLocalCutRead
import UltimateL_WoodinGHWadgeTable

/-! Read a rank from a real coding a sign, a continuous reduction,
an anchor and a point. This is an internal, single-valued real reader
even on a nonstandard model. The target need not name the cut family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhConeRankEdge / ghConeRankEdge_m (w R l h Q P B d c s x y) in M :=
  ⟪∃ p ∈ R, GhFixedSplit(w,l,h,p,x,y) ∧
    ∃ z ∈ R, GhFixedRun(Q,P,c,p,z) ∧ (z ∈ B ↔ s=d)⟫

theorem ghConeRankEdge_delta {n} (w R l h Q P B d c s x y : Term n) :
    (ghConeRankEdge_m w R l h Q P B d c s x y).IsDelta0 :=
  .existsMem _ (.conj (ghFixedSplit_delta ..) (.existsMem _
    (.conj (ghFixedRun_delta ..) (.iff (.mem _ _) (.atom ..)))))

set_predicate GhConeRankRead / ghConeRankRead_m (w R l h Q P B d p i) in M using Z, Z.1, J :=
  ⟪∃ a b c s u v C D o H, GhSplit(w,p,a,b) ∧ GhSplit(w,a,c,s) ∧ GhSplit(w,b,u,v) ∧
    Formula.satisfies_isRelation_iff(C) ∧
    (∀ x y, rd_entry0_sat_l(x,y,C) ↔ x ∈ R ∧ y ∈ R ∧ GhConeRankEdge(w,R,l,h,Q,P,B,d,c,s,x,y)) ∧
    (∀ x, x ∈ D ↔ x ∈ R ∧ rd_entry0_sat_l(x,u,C)) ∧
    wc_map_sat_l(D,C,o,H) ∧ rd_entry0_sat_l(v,i,H)⟫

set_option maxHeartbeats 1100000 in
theorem gh_cone_rank_unique {w R l h Q P B d p i j : M.Domain} (hw : M.IsOmega w)
    (r : GhConeRankRead Z w R l h Q P B d p i) (t : GhConeRankRead Z w R l h Q P B d p j) : i=j := by
  obtain ⟨a,b,c,s,u,v,C,D,o,H,sp,sa,sb,rel,rC,rD,map,vi⟩ := r
  obtain ⟨a',b',c',s',u',v',C',D',o',H',sp',sa',sb',rel',rC',rD',map',vj⟩ := t
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw sp sp'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw sa sa'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw sb sb'
  obtain rfl := rel.eq_of_pairMember_iff Z.1 rel' (fun x y => (rC x y).trans (rC' x y).symm)
  obtain rfl := Z.1.eq_of_same_members D D' (fun x => (rD x).trans (rD' x).symm)
  obtain rfl := map.graph_unique_l Z map'
  exact (fn0_function_l K map.function).1.2 _ _ _ vi vj

set_option maxHeartbeats 1000000 in
theorem gh_cone_rank_function {w R κ z : M.Domain} (hw : M.IsOmega w) (zk : M.mem z κ)
    (l h Q P B d : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo J F R κ ∧
      ∀ p i, M.mem p R → M.mem i κ → GhConeRankRead Z w R l h Q P B d p i → Rd_entry_d p i F := by
  obtainₛ (point) F,fn,read := ⟪p ∈ R ↦ i ∈ κ |
    (i ∈ κ ∧ GhConeRankRead(w,R,l,h,Q,P,B,d,p,i)) ∨
    (i = z ∧ ¬ ∃ j ∈ κ, GhConeRankRead(w,R,l,h,Q,P,B,d,p,j))⟫ using J
  case value =>
    intro p _
    by_cases hit : ∃ j, M.mem j κ ∧ GhConeRankRead Z w R l h Q P B d p j
    · obtain ⟨i,ik,c⟩ := hit
      refine ⟨i,ik,.inl ⟨ik,c⟩,?_⟩
      rintro m (⟨_,c'⟩|⟨_,no⟩)
      · exact gh_cone_rank_unique Z hw c c'
      · exact (no ⟨i,ik,c⟩).elim
    · exact ⟨z,zk,.inr ⟨rfl,hit⟩,fun _ h => h.elim (fun yes => (hit ⟨_,yes⟩).elim) (fun no => no.1.symm)⟩
  exact ⟨F,fn,fun p i pr ik h => (read p i).mpr ⟨pr,.inl ⟨ik,h⟩⟩⟩

#print axioms gh_cone_rank_unique
#print axioms gh_cone_rank_function
end UltimateL.Intro.RankMarker
