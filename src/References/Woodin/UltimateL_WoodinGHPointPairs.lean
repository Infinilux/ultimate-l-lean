import UltimateL_WoodinGHPointNames

/-! Binary tests may be pulled back along any pair of continuously varying real names. -/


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
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {test : M.Domain → M.Domain → Prop}

include real ad dc th coord in
theorem gh_pc_binary (p : GhPointclass Z w R θ (fun x => test (l x) (r x))) :
    GhBinaryTest Z w R θ test := by
  intro α β na nb
  have t := gh_pc_true Z real ad dc th p
  have h := gh_pc_and Z real ad dc th
    (gh_pc_eq Z real ad dc th t (gh_real_comp Z real na coord.1)
      (gh_real_comp Z real coord.1 coord.2.1))
    (gh_pc_and Z real ad dc th
      (gh_pc_eq Z real ad dc th t (gh_real_comp Z real nb coord.1)
        (gh_real_comp Z real coord.2.1 coord.2.1))
      (gh_pc_subst Z real ad dc th coord.2.1 p))
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord
    (body := fun x y => α x = l y ∧ β x = r y ∧ test (l y) (r y)) h)
  intro x xf
  constructor
  · rintro ⟨y,_,u,v,ok⟩
    rw [u,v]
    exact ok
  · intro ok
    obtain ⟨y,yf,u,v⟩ := coord.2.2 _ _ (na.2.2 x xf) (nb.2.2 x xf)
    exact ⟨y,(real.2 y).mpr (fn0_function_l K yf),u.symm,v.symm,by rw [u,v]; exact ok⟩

include real ad dc th coord spl top in
theorem gh_pc_split (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => GhSplit Z w (α x) (β x) (γ x)) := by
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_eq Z real ad dc th top (gh_real_comp Z real coord.1 na) nb)
    (gh_pc_eq Z real ad dc th top (gh_real_comp Z real coord.2.1 na) ng))
  intro x xf
  have h := spl _ (na.2.2 x xf)
  change l (α x) = β x ∧ r (α x) = γ x ↔ _
  exact ⟨fun e => by rw [← e.1, ← e.2]; exact h,fun k => gh_split_eq Z real.1 h k⟩

include real ad dc th coord spl top in
theorem gh_pc_tag (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (a : M.Domain) :
    GhPointclass Z w R θ (fun x => GhTagPair Z w R a (α x) (β x) (γ x)) := by
  have h := gh_real_comp Z real coord.2.1 na
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_const Z real ad dc th top (gh_real_comp Z real coord.1 na) a)
    (gh_pc_split Z real ad dc th coord spl top h nb ng))
  intro x xf
  have v := spl _ (na.2.2 x xf)
  constructor
  · rintro ⟨eq,get⟩
    change l (α x) = a at eq
    exact ⟨r (α x),(real.2 _).mpr (fn0_function_l K (h.2.2 x xf)),eq ▸ v,get⟩
  · rintro ⟨u,_,e,k⟩
    obtain ⟨p,q⟩ := gh_split_eq Z real.1 v e
    exact ⟨p,by change GhSplit Z w (r (α x)) _ _; rw [q]; exact k⟩

#print axioms gh_pc_binary
#print axioms gh_pc_split
#print axioms gh_pc_tag
end UltimateL.Intro.RankMarker
