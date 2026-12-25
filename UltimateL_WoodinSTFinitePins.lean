import UltimateL_WoodinSTDeltaParameters

/-! Pin finitely many arbitrary real names without making them OD.
Every quantifier used to fix a parameter remains a real quantifier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H P F Y : M.Domain} {π : M.Domain → M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
theorem gh_st_pin_many {n : Nat} (a : Fin n → M.Domain) (ar : ∀ i, M.mem (a i) R)
    (body : M.Domain → (Fin n → M.Domain) → Prop)
    (pc : ∀ u v, GhRealName (M:=M) w u → GhVariables (M:=M) w (n:=n) v →
      GhPointclass Z w R θ (fun x => body (u x) (v x))) :
    GhPointclass Z w R θ (fun x => body x a) := by
  induction n with
  | zero =>
    exact pc _ (fun _ => a) (gh_real_id Z real) (fun i => i.elim0)
  | succ n ih =>
    obtain ⟨l,r,co⟩ := gh_coordinates Z real
    let b (i : Fin n) := a i.succ
    let expand (y : M.Domain) (z : Fin n → M.Domain) :=
      Fin.cases (motive:=fun _ => M.Domain) y z
    have eq : expand (a 0) b = a := funext (Fin.cases rfl (fun _ => rfl))
    rw [← eq]
    apply gh_pc_pin_real Z real ad dc th co (ar 0) (fun x y => body x (expand y b))
    apply ih b (fun i => ar i.succ) (fun x z => body (l x) (expand (r x) z))
    intro u v nu nv
    exact pc (fun x => l (u x)) (fun x => expand (r (u x)) (v x))
      (gh_real_comp Z real co.1 nu) (Fin.cases (gh_real_comp Z real co.2.1 nu) nv)

include real ad dc th in
theorem gh_st_pin_values (atls : GhSTAtlas Z w R θ H Y P F π)
    {n : Nat} (a : Fin n → M.Domain) (ay : ∀ i, M.mem (a i) Y)
    (body : M.Domain → (Fin n → M.Domain) → Prop)
    (pc : ∀ u v, GhRealName (M:=M) w u → GhVariables (M:=M) w (n:=n) v →
      GhPointclass Z w R θ (fun x => body (u x) (fun i => π (v x i)))) :
    GhPointclass Z w R θ (fun x => body x a) := by
  have one i : ∃ t, M.mem t R ∧ π t = a i := by
    obtain ⟨t,tr,hit⟩ := atls.map.onto _ (ay i)
    exact ⟨t,tr,(fn0_function_l K atls.map.function).1.2 _ _ _ (atls.read _ tr) hit⟩
  let d i := Classical.choose (one i)
  have read i : M.mem (d i) R ∧ π (d i) = a i := Classical.choose_spec (one i)
  have eq : (fun i => π (d i)) = a := funext (fun i => (read i).2)
  rw [← eq]
  exact gh_st_pin_many Z real ad dc th d (fun i => (read i).1)
    (fun x z => body x (fun i => π (z i))) pc

#print axioms gh_st_pin_many
#print axioms gh_st_pin_values
end UltimateL.Intro.RankMarker
