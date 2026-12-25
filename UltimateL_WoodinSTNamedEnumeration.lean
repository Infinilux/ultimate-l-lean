import UltimateL_WoodinSTEnumeration

/-! One real relation, using the literal input x and a real *name*
for an enumerating graph.  The relation belongs to the presented
pointclass and has no empty section. This does not select a name
uniformly in that pointclass. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTEnumRow / ghSTEnumRow_m (H S w F x b) in M using Z, Z.1 :=
  ⟪∃ e ∈ H, rd_entry0_sat_l(b,e,F) ∧ GhSTEnumeration(H,S,w,x,e)⟫

variable {w R θ η H S ξ P F Y x b d c : M.Domain} {π : M.Domain → M.Domain}
   (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
   (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (atls : GhSTAtlas Z w R θ H Y P F π)
   (xr : M.mem x R) (dx : GhSDegree S R x d)
   (value : GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d c)

include atls in
theorem gh_st_named_row (br : M.mem b R) :
    GhSTEnumRow (M:=M) H S w F x b ↔ GhSTEnumeration (M:=M) H S w x (π b) := by
  refine ⟨?_,fun hit => ⟨π b,hit.1,atls.read _ br,hit⟩⟩
  rintro ⟨e,_,be,hit⟩
  rw [(fn0_function_l K atls.map.function).1.2 b _ _ (atls.read _ br) be]
  exact hit

include real ad dc card we hh xe sub atls xr dx value in
theorem gh_st_named_enum_iff (br : M.mem b R) :
    GhSTEnumRow (M:=M) H S w F x b ↔ GhSTOnto (M:=M) w c (π b) :=
  (gh_st_named_row Z atls br).trans
    (gh_st_enumeration_iff Z real ad dc card we hh xe sub xr dx value)

include real ad dc card we hh xe sub atls xr in
theorem gh_st_named_total : ∃ b, M.mem b R ∧ GhSTEnumRow (M:=M) H S w F x b := by
  obtain ⟨d,dx⟩ := gh_s_degree_exists Z S R x
  obtain ⟨T,seed⟩ := seed_exists Z S x
  let W := la_model_zf_l T Z seed.transitive
  have ow := (la_omega_l T Z seed.transitive real.1).isOrdinal (ZF.modelsKP W)
  obtain ⟨a,v,_⟩ := gh_larson_omega_two_value_exists_unique W ow
  have val := (gh_larson_omega_two_read Z real.1 (δ:=a.val) xr dx seed).mpr ⟨a.property,v⟩
  obtain ⟨e,en⟩ := gh_st_enumeration_exists Z real ad dc card we hh xe sub xr dx val
  obtain ⟨b,br,be⟩ := atls.map.onto e (atls.map.transitive _ atls.hull _ en.1)
  exact ⟨b,br,e,en.1,be,en⟩

include real ad dc th card we hh xe sub atls in
set_option maxHeartbeats 1900000 in
theorem gh_st_named_test :
    GhBinaryTest Z w R θ (GhSTEnumRow (M:=M) H S w F) := by
  have lim := gh_st_hereditary_limit Z real.1 card we
  have sh := ZF.h_subsets_l J Z lim hh (ZF.h_ordinal_l J Z lim hh xe) _ sub
  have wh := ZF.h_ordinal_l J Z lim hh we
  have all : M.MemberSubset R Y := fun u ur =>
    atls.map.transitive _ atls.hull _ (gh_st_real_hereditary Z real card we hh u ur)
  have present : GhBinaryTest Z w R θ (fun a b => GhSTEnumeration (M:=M) H S w (π a) (π b)) := by
    intro a b na nb
    let φ : Formula 1 5 := ghSTEnumeration_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    have cl : φ.FreeClosed := ghSTEnumeration_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
    have del : φ.IsDelta0 := gh_st_enumeration_delta ..
    let v (z : M.Domain) (i : Fin 2) := [a z,b z].get i
    have nv : GhVariables (M:=M) w v := Fin.cases na (Fin.cases nb (fun i => i.elim0))
    apply gh_pc_congr Z (gh_st_delta_parameters Z real ad dc th atls sh wh (n:=2) φ cl del v nv)
    intro z _
    exact ghSTEnumeration_sat_l Z
      (ghSTPinEnv (M:=M) H S w (fun i => π (v z i))) (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4)
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro a b na nb
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun t u =>
    GhRealRow Z w R P u (a t) ∧ GhSTEnumeration (M:=M) H S w (π u) (π (b t)))
    (gh_pc_and Z real ad dc th (atls.rows co.2.1 (gh_real_comp Z real na co.1))
      (present co.2.1 (gh_real_comp Z real nb co.1))))
  intro t tf
  have ar := (real.2 _).mpr (fn0_function_l K (na.2.2 _ tf))
  have br := (real.2 _).mpr (fn0_function_l K (nb.2.2 _ tf))
  rw [gh_st_named_row Z atls br]
  constructor
  · rintro ⟨u,ur,row,hit⟩
    have eq := (fn0_function_l K atls.map.function).1.2 u _ _ (atls.read _ ur)
      (gh_real_row_value Z atls.map (gh_forward_congr Z atls.map atls.edge) row)
    exact eq ▸ hit
  intro hit
  have choice := gh_choice_of_dc Z real.1 ⟨a t,ar⟩ dc
  obtain ⟨u,ur,row,ua⟩ := gh_real_row_of_cover Z real choice all atls.map atls.edge ar
  have eq := (fn0_function_l K atls.map.function).1.2 u _ _ (atls.read _ ur) ua
  exact ⟨u,ur,row,by rw [eq];exact hit⟩

#print axioms gh_st_named_enum_iff
#print axioms gh_st_named_total
#print axioms gh_st_named_test
end UltimateL.Intro.RankMarker
