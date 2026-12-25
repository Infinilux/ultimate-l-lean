import UltimateL_WoodinSTSelectedRows

/-! Test a local rank by a name in the fixed SCS quotient.
We quantify over real names only, without assuming the quotient
map itself is a set of reals in the pointclass. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H S F G L P Y η ξ : M.Domain} {π : M.Domain → M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (card : M.IsCardinal J η) (we : M.mem w η)
    (hh : H_d J η H)
    (atls : GhSTAtlas Z w R θ H Y P F π)
    (choice : GhSTChoice Z w R θ H S F G)
    (table : ∀ i x a, GhSTValue (M:=M) L i x a ↔
      M.mem i R ∧ M.mem x R ∧ GhSTSelected (M:=M) w F G i x a)

include real ad dc th atls in
set_option maxHeartbeats 1300000 in
theorem gh_st_entry_test (wh : M.mem w H) {i b a}
    (ni : GhRealName (M:=M) w i) (nb : GhRealName (M:=M) w b) (na : GhRealName (M:=M) w a) :
    GhPointclass Z w R θ (fun z => GhSTEntry (M:=M) w (π (i z)) (π (b z)) (π (a z))) := by
  let φ : Formula 1 6 := ghSTEntry_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have cl : φ.FreeClosed := ghSTEntry_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have del : φ.IsDelta0 := gh_st_entry_delta ..
  let v (z : M.Domain) (j : Fin 3) := [i z,b z,a z].get j
  have nv : GhVariables (M:=M) w v := Fin.cases ni (Fin.cases nb (Fin.cases na (fun j => j.elim0)))
  apply gh_pc_congr Z (gh_st_delta_parameters Z real ad dc th atls wh wh (n:=3) φ cl del v nv)
  intro z _
  exact ghSTEntry_sat_l Z
    (ghSTPinEnv (M:=M) H w w (fun j => π (v z j))) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

include real ad dc th card we hh atls choice table in
set_option maxHeartbeats 2200000 in
theorem gh_st_value_test {i x a}
    (ni : GhRealName (M:=M) w i) (nx : GhRealName (M:=M) w x) (na : GhRealName (M:=M) w a) :
    GhPointclass Z w R θ (fun z => GhSTValue (M:=M) L (i z) (x z) (π (a z))) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have wh := ZF.h_ordinal_l J Z (gh_st_hereditary_limit Z real.1 card we) hh we
  let hit (t b u : M.Domain) :=
    GhRealRow Z w R P u (i t) ∧ GhSTEntry (M:=M) w (π u) (π b) (π (a t))
  have pair : GhPointclass Z w R θ (fun t => ∃ u, M.mem u R ∧ hit (l t) (r t) u) :=
    gh_pc_ex Z real ad dc th co (body:=fun t u => hit (l t) (r t) u)
      (gh_pc_and Z real ad dc th
        (atls.rows co.2.1 (gh_real_comp Z real ni (gh_real_comp Z real co.1 co.1)))
        (gh_st_entry_test Z real ad dc th atls wh co.2.1 (gh_real_comp Z real co.2.1 co.1)
          (gh_real_comp Z real na (gh_real_comp Z real co.1 co.1))))
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun t b =>
    Rd_entry_d (x t) b G ∧ ∃ u, M.mem u R ∧ hit t b u)
    (gh_pc_and Z real ad dc th (choice.test (gh_real_comp Z real nx co.1) co.2.1) pair))
  intro t tf
  have xr := (real.2 _).mpr (fn0_function_l K (nx.2.2 _ tf))
  have ir := (real.2 _).mpr (fn0_function_l K (ni.2.2 _ tf))
  have eq u (ur : M.mem u R) (row : GhRealRow Z w R P u (i t)) : π u = i t :=
    (fn0_function_l K atls.map.function).1.2 u _ _ (atls.read _ ur)
      (gh_real_row_value Z atls.map (gh_forward_congr Z atls.map atls.edge) row)
  constructor
  · rintro ⟨b,_,xb,u,ur,row,en⟩
    rw [eq u ur row] at en
    exact (table _ _ _).mpr ⟨ir,xr,(gh_st_selected_iff Z atls choice xb).mpr en⟩
  intro read
  obtain ⟨b,br,xb⟩ := choice.graph.2.1 _ xr
  have entry := (gh_st_selected_iff Z atls choice xb).mp ((table _ _ _).mp read).2.2
  have all : M.MemberSubset R Y := fun u ur =>
    atls.map.transitive _ atls.hull _ (gh_st_real_hereditary Z real card we hh u ur)
  obtain ⟨u,ur,row,_⟩ := gh_real_row_of_cover Z real (gh_choice_of_dc Z real.1 ⟨i t,ir⟩ dc)
    all atls.map atls.edge ir
  exact ⟨b,br,xb,u,ur,row,by rw [eq u ur row];exact entry⟩

#print axioms gh_st_entry_test
#print axioms gh_st_value_test
end UltimateL.Intro.RankMarker
