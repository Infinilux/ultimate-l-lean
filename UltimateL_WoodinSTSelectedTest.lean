import UltimateL_WoodinSTEntryTest

/-! Strict comparison is an existential test of two actual
value names and their quotient edge. This works for every pair of
local indices, not only for indices in the countable covering list. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H S F G L P Y η : M.Domain} {π : M.Domain → M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (card : M.IsCardinal J η) (we : M.mem w η)
    (hh : H_d J η H)
    (atls : GhSTAtlas Z w R θ H Y P F π)
    (choice : GhSTChoice Z w R θ H S F G)
    (table : ∀ i x a, GhSTValue (M:=M) L i x a ↔
      M.mem i R ∧ M.mem x R ∧ GhSTSelected (M:=M) w F G i x a)

include hh atls choice table in
theorem gh_st_value_name {i x a} (value : GhSTValue (M:=M) L i x a) :
    ∃ b, M.mem b R ∧ π b = a := by
  obtain ⟨_,xr,sel⟩ := (table _ _ _).mp value
  obtain ⟨b,br,xb⟩ := choice.graph.2.1 _ xr
  obtain ⟨_,_,_,na⟩ := (gh_st_selected_iff Z atls choice xb).mp sel
  have en := (gh_st_named_row Z atls br).mp (choice.good _ _ xb)
  obtain ⟨_,_,_,_,c,ch,_,onto⟩ := en
  have ah := ZF.h_transitive_l J Z hh c ch a (onto.1.bound_l na).2
  obtain ⟨u,ur,ua⟩ := atls.map.onto a (atls.map.transitive _ atls.hull _ ah)
  exact ⟨u,ur,(fn0_function_l K atls.map.function).1.2 u _ _ (atls.read _ ur) ua⟩

include real ad dc th card we hh atls choice table in
set_option maxHeartbeats 1900000 in
theorem gh_st_selected_test : GhSTLocalTest Z w R θ L := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro i x j y ni nx nj ny
  let hit (t a b : M.Domain) := GhSTValue (M:=M) L (j t) (y t) (π b) ∧ Rd_entry_d a b P
  have pair : GhPointclass Z w R θ (fun t => ∃ b, M.mem b R ∧ hit (l t) (r t) b) :=
    gh_pc_ex Z real ad dc th co (body:=fun t b => hit (l t) (r t) b)
      (gh_pc_and Z real ad dc th
        (gh_st_value_test Z real ad dc th card we hh atls choice table
          (gh_real_comp Z real nj (gh_real_comp Z real co.1 co.1))
          (gh_real_comp Z real ny (gh_real_comp Z real co.1 co.1)) co.2.1)
        (atls.edges (gh_real_comp Z real co.2.1 co.1) co.2.1))
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun t a =>
    GhSTValue (M:=M) L (i t) (x t) (π a) ∧ ∃ b, M.mem b R ∧ hit t a b)
    (gh_pc_and Z real ad dc th (gh_st_value_test Z real ad dc th card we hh atls choice table
      (gh_real_comp Z real ni co.1) (gh_real_comp Z real nx co.1) co.2.1) pair))
  intro t _
  constructor
  · rintro ⟨a,ar,ia,b,br,jb,ab⟩
    exact ⟨π a,π b,ia,jb,(atls.edge a b _ _ (atls.read _ ar) (atls.read _ br)).mp ab⟩
  rintro ⟨p,q,ip,jq,pq⟩
  obtain ⟨a,ar,rfl⟩ := gh_st_value_name Z hh atls choice table ip
  obtain ⟨b,br,rfl⟩ := gh_st_value_name Z hh atls choice table jq
  exact ⟨a,ar,ip,b,br,jq,(atls.edge a b _ _ (atls.read _ ar) (atls.read _ br)).mpr pq⟩

#print axioms gh_st_value_name
#print axioms gh_st_selected_test
end UltimateL.Intro.RankMarker
