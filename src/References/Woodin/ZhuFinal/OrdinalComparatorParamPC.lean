import UltimateL_WoodinGHRelativeProjective
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1200000

def moveSlot {n m:Nat}:Sum (Fin n) (Fin (m+1))→Sum (Fin (n+1)) (Fin m)
  | .inl i=>.inl i.succ
  | .inr i=>Fin.cases (.inl 0) Sum.inr i

/-- Real-template pointclass closure with arbitrary literal real constants.
The constants are fixed by actual equality and projection, not by an
unwarranted ordinal-definability claim. -/
theorem pointclass_parameters {w R θ A:M.Domain} (real:Baire_d J w R)
    (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ) (pres:GhPresented Z w R θ A)
    {k:Nat} (φ:Rt_form_m k) : ∀ (m n:Nat) (v:M.Domain→Fin n→M.Domain),
      GhVariables (M:=M) w v→∀ (par:Fin m→M.Domain), (∀ i,M.mem (par i) R)→
      ∀ slots:Fin k→Sum (Fin n) (Fin m),
      GhPointclass Z w R θ (fun x=>Rt_truth_d A R φ (fun i=>(slots i).elim (v x) par)) := by
  intro m
  induction m with
  | zero =>
    intro n v names par pr slots
    apply gh_relative_projective_pointclass Z real ad dc th pres
    intro i
    cases h:slots i with
    | inr j => exact j.elim0
    | inl j => simp only [h,Sum.elim_inl]; exact names j
  | succ m ih =>
    intro n v names par pr slots
    obtain ⟨l,r,coord⟩:=gh_coordinates Z real
    let v' (x:M.Domain):Fin (n+1)→M.Domain:=Fin.cases (r x) (v (l x))
    let par' (i:Fin m):M.Domain:=par i.succ
    have yes:=ih (n+1) v' (gh_variables_push Z real coord names) par' (fun i=>pr i.succ) (moveSlot ∘ slots)
    have eq x : (fun i:Fin k=>(moveSlot (slots i)).elim (v' x) par')=
        (fun i:Fin k=>(slots i).elim (v (l x)) (Fin.cases (r x) par')) := by
      funext i
      cases h:slots i with
      | inl j => rfl
      | inr j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rfl
    have yes' := gh_pc_congr Z yes (fun x _=>Iff.of_eq (congrArg (Rt_truth_d A R φ) (eq x)))
    have pin:=gh_pc_const Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) coord.2.1 (par 0)
    have hit:=gh_pc_ex Z real ad dc th coord
      (body:=fun x y=>Rt_truth_d A R φ (fun i=>(slots i).elim (v x) (Fin.cases y par'))∧y=par 0)
      (gh_pc_and Z real ad dc th yes' pin)
    apply gh_pc_congr Z hit
    intro x _
    have e:Fin.cases (par 0) par'=par:=funext (Fin.cases rfl (fun _=>rfl))
    exact ⟨fun ⟨y,yr,h,hy⟩=>by subst y; rw [e] at h; exact h,
      fun h=>⟨par 0,pr 0,e.symm ▸ h,rfl⟩⟩

#print axioms pointclass_parameters
end UltimateL.RouteUniform
