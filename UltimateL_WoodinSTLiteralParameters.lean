import UltimateL_WoodinSTHereditaryOmegaTwo
import UltimateL_WoodinGHGraphTest

/-! Pass from a test of names in one quotient to the literal two
real parameters. No canonical section of the quotient is required.
Only finite combinations and quantification over real names are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ f g P F Y B : M.Domain}
   (real : Baire_d J w R) (idx : Kc_index_d J w f g)
   (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
   (wf : Wc_map_d R P Y F)
   (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
   (rd : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
     ∃ c, GhCodePair w f g a b c ∧ M.mem c B)

include real idx ad dc th rd in
theorem gh_st_row_test (br : M.MemberSubset B R) (p : GhPresented Z w R θ B) :
    GhBinaryTest Z w R θ (GhRealRow Z w R P) := by
  intro a x na nx
  let body (z u v _ : M.Domain) := Rt_truth_d B R gh_row_real_t (fun j => [a z,x z,u,v].get j)
  have fr := (real.2 _).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 _).mpr (fn0_function_l K idx.snd)
  have pc : GhPointclass Z w R θ (fun z => body z f g f) := by
    apply gh_pc_pin_three Z real ad dc th fr gr fr body
    intro u v q s nu nv nq _
    exact gh_relative_projective_pointclass Z real ad dc th p gh_row_real_t
      (fun t j => [a (u t),x (u t),v t,q t].get j)
      (Fin.cases (gh_real_comp Z real na nu) (Fin.cases (gh_real_comp Z real nx nu)
        (Fin.cases nv (Fin.cases nq (fun i => i.elim0)))))
  apply gh_pc_congr Z pc
  intro z zf
  have ar := (real.2 _).mpr (fn0_function_l K (na.2.2 z zf))
  have xr := (real.2 _).mpr (fn0_function_l K (nx.2.2 z zf))
  exact (gh_four_real_truth_dc Z real dc idx br ar xr gh_row_hc_t).trans
    (gh_row_hc_truth Z real idx ar xr rd)

include real ad dc th wf edge in
set_option maxHeartbeats 1400000 in
theorem gh_st_literal_binary (all : M.MemberSubset R Y)
    (rows : GhBinaryTest Z w R θ (GhRealRow Z w R P))
    (π : M.Domain → M.Domain) (read : ∀ a, M.mem a R → Rd_entry_d a (π a) F)
    (test : M.Domain → M.Domain → Prop)
    (onNames : GhBinaryTest Z w R θ (fun a b => test (π a) (π b))) :
    GhBinaryTest Z w R θ test := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro a b na nb
  have rr {v : M.Domain} (h : Fn0_d w w v) := (real.2 _).mpr (fn0_function_l K h)
  let left (x z : M.Domain) := GhRealRow Z w R P z (a x)
  let right (x y z : M.Domain) := GhRealRow Z w R P z (b x) ∧ test (π y) (π z)
  have two : GhPointclass Z w R θ (fun x => ∃ z, M.mem z R ∧ right (l x) (r x) z) :=
    gh_pc_ex Z real ad dc th co (body:=fun x z => right (l x) (r x) z)
      (gh_pc_and Z real ad dc th
        (rows co.2.1 (gh_real_comp Z real nb (gh_real_comp Z real co.1 co.1)))
        (onNames (gh_real_comp Z real co.2.1 co.1) co.2.1))
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun x y =>
    left x y ∧ ∃ z, M.mem z R ∧ right x y z)
    (gh_pc_and Z real ad dc th (rows co.2.1 (gh_real_comp Z real na co.1)) two))
  intro x xf
  have choice := gh_choice_of_dc Z real.1 ⟨x,rr xf⟩ dc
  have value (t : M.Domain) (tr : M.mem t R) (v : M.Domain) (vt : GhRealRow Z w R P t v) :
      π t=v := (fn0_function_l K wf.function).1.2 t _ _ (read t tr)
        (gh_real_row_value Z wf (gh_forward_congr Z wf edge) vt)
  constructor
  · rintro ⟨y,yr,ya,z,zr,zb,hit⟩
    rw [← value y yr _ ya,← value z zr _ zb]
    exact hit
  intro hit
  obtain ⟨y,yr,ya,_⟩ := gh_real_row_of_cover Z real choice all wf edge (rr (na.2.2 _ xf))
  obtain ⟨z,zr,zb,_⟩ := gh_real_row_of_cover Z real choice all wf edge (rr (nb.2.2 _ xf))
  exact ⟨y,yr,ya,z,zr,zb,by rw [value y yr _ ya,value z zr _ zb];exact hit⟩

#print axioms gh_st_row_test
#print axioms gh_st_literal_binary
end UltimateL.Intro.RankMarker
