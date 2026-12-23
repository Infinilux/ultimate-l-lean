import UltimateL_WoodinGHUnionTopMap

/-! The exact ordinal cut of the SCS union. Membership of an ordinal κ is equivalent to an internal norm of length κ+1 with a measured comparison, including the case κ=0. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

include real idx ad dc th un in
set_option maxHeartbeats 2500000 in
theorem gh_union_successor_norm (ok : M.IsOrdinal κ) (su : M.SuccessorOf η κ)
    (ku : M.mem κ U) : GhPresentedNorm Z w R θ η := by
  obtain ⟨T,kt,P,F,_,B,wc,_,trees,edge,read,_⟩ := (gh_parameter_union_iff Z real idx un κ).mp ku
  obtain ⟨e,er,ek⟩ := wc.onto κ kt
  obtain ⟨G,gf,go,law⟩ := gh_union_top_map Z ok su wc ek edge
  have p := (gh_martin_two_suslin Z real ad dc th trees).1
  have pr : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    gh_presented_edges_pc Z real ad dc th p read
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  let body t i := Rd_entry_d (l t) i P ∧ (Rd_entry_d (r t) i P → Rd_entry_d (l t) (r t) P)
  have lt := gh_real_comp Z real co.1 co.1
  have rt := gh_real_comp Z real co.2.1 co.1
  have pc : GhPointclass Z w R θ (fun t => body t e) :=
    gh_pc_pin_real Z real ad dc th co er body (gh_pc_and Z real ad dc th (pr lt co.2.1)
      (gh_pc_imp Z real ad dc th (pr rt co.2.1) (pr lt rt)))
  obtain ⟨Y,yp,test⟩ := pc
  refine ⟨G,Y,gf,go,yp,?_⟩
  intro t tr a ar b br code
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) code
  exact (test t tf).trans (law _ _ ar br).symm

include real idx ad dc th in
set_option maxHeartbeats 2500000 in
theorem gh_union_norm_quotient (oh : M.IsOrdinal η) (norm : GhPresentedNorm Z w R θ η) :
    GhSCSQuotient Z w R f g η := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  apply gh_union_of_binary Z real idx ad dc th oh.transitive fn onto
    (test:=GhRankLt (M:=M) η F) @cmp
  intro a b i j ai bj
  constructor
  · rintro ⟨u,_,au,v,_,bv,uv⟩
    obtain rfl := fn.1.2 _ _ _ ai au
    obtain rfl := fn.1.2 _ _ _ bj bv
    exact uv
  intro ij
  exact ⟨i,fn.output_mem_of_pairMember ai,ai,j,fn.output_mem_of_pairMember bj,bj,ij⟩

include real idx ad dc th un in
theorem gh_union_ordinal_iff (ok : M.IsOrdinal κ) (oh : M.IsOrdinal η) (su : M.SuccessorOf η κ) :
    M.mem κ U ↔ GhPresentedNorm Z w R θ η :=
  ⟨gh_union_successor_norm Z real idx ad dc th un ok su,fun n =>
    (un κ).mpr ⟨η,su.predecessor_mem,gh_union_norm_quotient Z real idx ad dc th oh n⟩⟩

#print axioms gh_union_successor_norm
#print axioms gh_union_norm_quotient
#print axioms gh_union_ordinal_iff
end UltimateL.Intro.RankMarker
