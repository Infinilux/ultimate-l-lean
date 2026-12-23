import UltimateL_WoodinGHPointclass

/-! Existential quantification along an internal closed relation, allowing arbitrary real parameters. -/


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

include real in
theorem gh_plain_closed {H : M.Domain} {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Fn0_d w w x → Fn0_d w w y → (Rd_entry_d x y H ↔ P x y))
    (cl : GhPairClosed (M := M) w P) :
    ∃ B, ∀ x y, Fn0_d w w x → Fn0_d w w y →
      (GhClosedPair (M := M) w B x y ↔ P x y) := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtainₛ B,_rel,b := ⟪s,t ∈ I | GhCompatible(R,H,s,t)⟫ using J
  refine ⟨B,?_⟩
  intro x y xf yf
  constructor
  · intro h
    apply cl x y xf yf
    intro n nw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K xf) nw
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K yf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    have ty := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc
    have sn := fn0_of_function_l K sf
    have tn := fn0_of_function_l K tf
    obtain ⟨u,ur,v,vr,su,tv,uv⟩ := ((b s t).mp (h n s t nw sn sx tn ty)).2.2
    have uf := fn0_of_function_l K ((real.2 u).mp ur)
    have vf := fn0_of_function_l K ((real.2 v).mp vr)
    exact ⟨u,v,uf,vf,gh_near_prefix Z sn xf uf sx su,gh_near_prefix Z tn yf vf ty tv,
      (read u v uf vf).mp uv⟩
  · intro h n s t nw sf sx tf ty
    exact (b s t).mpr ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,
      (idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,x,(real.2 x).mpr (fn0_function_l K xf),
      y,(real.2 y).mpr (fn0_function_l K yf),sx,ty,(read x y xf yf).mpr h⟩

include real ad dc th in
theorem gh_pc_project {B : M.Domain} {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Fn0_d w w x → Fn0_d w w y → (GhClosedPair (M := M) w B x y ↔ P x y))
    (yes : GhPointclass Z w R θ h) :
    GhPointclass Z w R θ (fun x => ∃ y, Fn0_d w w y ∧ P x y ∧ h y) := by
  obtain ⟨E,pe,law⟩ := yes
  obtainₛ A,a := ⟪x ∈ R | ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,B,x,y) ∧ y ∈ E⟫
  have hit x (xf : Fn0_d w w x) := (a x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))
  have sub : M.MemberSubset A R := fun x xa => ((a x).mp xa).1
  refine ⟨A,(gh_plain_project Z real ad dc th (gh_denormalize Z real ad dc th pe)
    sub (J₀ := B) hit).1,fun x xf => (hit x xf).trans ?_⟩
  exact exists_congr fun y => and_congr_right fun yf => and_congr (read x y xf yf) (law y yf)

include real ad dc th in
theorem gh_pc_closed_ex {H : M.Domain} {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Fn0_d w w x → Fn0_d w w y → (Rd_entry_d x y H ↔ P x y))
    (cl : GhPairClosed (M := M) w P) (yes : GhPointclass Z w R θ h) :
    GhPointclass Z w R θ (fun x => ∃ y, Fn0_d w w y ∧ P x y ∧ h y) := by
  obtain ⟨_,b⟩ := gh_plain_closed Z real read cl
  exact gh_pc_project Z real ad dc th b yes

include real ad dc th in
theorem gh_pc_ex {body : M.Domain → M.Domain → Prop}
    (coord : GhCoordinates (M := M) w l r)
    (yes : GhPointclass Z w R θ (fun x => body (l x) (r x))) :
    GhPointclass Z w R θ (fun x => ∃ y, M.mem y R ∧ body x y) := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨B,_,read⟩ := gh_inverse_guard Z real idx coord.1
  apply gh_pc_congr Z (gh_pc_project Z real ad dc th read yes)
  intro x xf
  constructor
  · rintro ⟨u,uf,rfl,ok⟩
    exact ⟨r u,(real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 u uf)),ok⟩
  · rintro ⟨y,yr,h⟩
    obtain ⟨u,uf,p,q⟩ := coord.2.2 x y xf (fn0_of_function_l K ((real.2 y).mp yr))
    exact ⟨u,uf,p.symm,by rw [p,q]; exact h⟩

#print axioms gh_plain_closed
#print axioms gh_pc_project
#print axioms gh_pc_closed_ex
#print axioms gh_pc_ex
end UltimateL.Intro.RankMarker
