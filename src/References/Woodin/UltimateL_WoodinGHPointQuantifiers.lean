import UltimateL_WoodinGHPointHead

/-! Quantifying over internal naturals by reading a digit of a quantified real. -/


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

variable {δ₀ : M.Domain → M.Domain} (out : ∀ x, Fn0_d w w x → Rd_entry_d z (δ₀ x) x)

theorem gh_digit_read {M : Structure.{0}} {w z : M.Domain} (zw : M.mem z w) :
    ∃ δ₀ : M.Domain → M.Domain, ∀ x, Fn0_d w w x → Rd_entry_d z (δ₀ x) x := by
  have h (x : M.Domain) : ∃ i, Fn0_d w w x → Rd_entry_d z i x := by
    by_cases xf : Fn0_d w w x
    · obtain ⟨i,_,ix⟩ := xf.2.1 z zw
      exact ⟨i,fun _ => ix⟩
    exact ⟨z,fun f => (xf f).elim⟩
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩

include Z out in
theorem gh_digit_eq (xf : Fn0_d w w x) (xi : Rd_entry_d z i x) : δ₀ x = i :=
  (fn0_function_l K xf).1.2 z _ _ (out x xf) xi

include real ad dc th coord zw out in
theorem gh_pc_exists_nat {body : M.Domain → M.Domain → Prop}
    (yes : GhPointclass Z w R θ (fun x => body (l x) (δ₀ (r x)))) :
    GhPointclass Z w R θ (fun x => ∃ i, M.mem i w ∧ body x i) := by
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord (body := fun x y => body x (δ₀ y)) yes)
  intro x _
  constructor
  · rintro ⟨y,yr,get⟩
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    exact ⟨_,(yf.bound_l (out y yf)).2,get⟩
  · rintro ⟨i,iw,get⟩
    obtain ⟨y,yf,law⟩ := fn0_constant_l K (A := w) iw
    have e := gh_digit_eq Z out yf ((law z i).mpr ⟨zw,rfl⟩)
    exact ⟨y,(real.2 y).mpr (fn0_function_l K yf),e.symm ▸ get⟩

include real ad dc th coord zw out in
theorem gh_pc_all_nat {body : M.Domain → M.Domain → Prop}
    (yes : GhPointclass Z w R θ (fun x => body (l x) (δ₀ (r x)))) :
    GhPointclass Z w R θ (fun x => ∀ i, M.mem i w → body x i) := by
  have no := gh_pc_exists_nat Z real ad dc th zw coord out (body := fun x i => ¬ body x i)
    (gh_pc_not Z real ad dc th yes)
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th no)
  exact fun _ _ => ⟨fun m i iw => Classical.byContradiction fun n => m ⟨i,iw,n⟩,
    fun m ⟨i,iw,n⟩ => n (m i iw)⟩

include real ad dc th np zw top out in
theorem gh_pc_lookup (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => GhUnpack Z w N (α x) (δ₀ (β x)) (γ x)) := by
  apply gh_pc_congr Z (gh_pc_row Z real ad dc th np zw top na nb ng)
  intro x xf
  have b := nb.2.2 x xf
  refine ⟨?_,fun p => ⟨_,(b.bound_l (out _ b)).2,out _ b,p⟩⟩
  rintro ⟨i,_,bi,get⟩
  rw [gh_digit_eq Z out b bi]
  exact get

#print axioms gh_digit_read
#print axioms gh_digit_eq
#print axioms gh_pc_exists_nat
#print axioms gh_pc_all_nat
#print axioms gh_pc_lookup
end UltimateL.Intro.RankMarker
