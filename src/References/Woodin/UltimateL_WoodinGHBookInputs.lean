import UltimateL_WoodinGHBookDispatch

/-! Four independent real inputs with definable continuous projections. The first real supplies the instruction digit. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

variable {w R θ A B C D G E F I J₀ H L P Q S T U V W X Y N o r i j k s t b x y z : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable {π f g h u v α β γ : M.Domain → M.Domain} {n m : Nat}
    {p q : M.Domain → M.Domain → Prop}
variable (book : GhBook Z w R θ π)

variable {a c d e j₁ t₁ O H₁ : M.Domain} {l r τ δ : M.Domain → M.Domain}
    (ew : M.mem e w) (ez : ∀ i, ¬ M.mem i e)
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

set_predicate GhFourInputs / ghFourInputs_m (w x t a b c) in M using Z, Z.1, J :=
  ⟪∃ y z, GhSplit(w,x,t,y) ∧ GhSplit(w,y,a,z) ∧ GhSplit(w,z,b,c)⟫

include real in
theorem gh_inputs_unique {a' b' c' t' : M.Domain} (p : GhFourInputs Z w x t a b c)
    (q : GhFourInputs Z w x t' a' b' c') : t = t' ∧ a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨y,z,h₁,h₂,h₃⟩ := p
  obtain ⟨y',z',k₁,k₂,k₃⟩ := q
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h₁ k₁
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h₂ k₂
  exact ⟨rfl,rfl,gh_split_eq Z real.1 h₃ k₃⟩

include real in
theorem gh_input_names : ∃ t a b c, GhRealName (M := M) w t ∧ GhRealName (M := M) w a ∧
    GhRealName (M := M) w b ∧ GhRealName (M := M) w c ∧
    ∀ x, Fn0_d w w x → GhFourInputs Z w x (t x) (a x) (b x) (c x) := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  have rr := gh_real_comp Z real co.2.1 co.2.1
  exact ⟨l,l ∘ r,l ∘ (r ∘ r),r ∘ (r ∘ r),co.1,gh_real_comp Z real co.1 co.2.1,
    gh_real_comp Z real co.1 rr,gh_real_comp Z real co.2.1 rr,
    fun x xf => ⟨_,_,split x xf,split _ (co.2.1.2.2 x xf),split _ (rr.2.2 x xf)⟩⟩

include real ew in
theorem gh_input_code (iw : M.mem i w) (ar : M.mem a R) (br : M.mem b R) (cr : M.mem c R) :
    ∃ x, M.mem x R ∧ ∃ t, GhFourInputs Z w x t a b c ∧ Rd_entry_d e i t := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  obtain ⟨t,tf,read⟩ := fn0_constant_l K (A := w) iw
  obtain ⟨z,zf,bz,cz⟩ := co.2.2 b c (fn0_of_function_l K ((real.2 _).mp br))
    (fn0_of_function_l K ((real.2 _).mp cr))
  obtain ⟨y,yf,ay,zy⟩ := co.2.2 a z (fn0_of_function_l K ((real.2 _).mp ar)) zf
  obtain ⟨x,xf,tx,yx⟩ := co.2.2 t y tf yf
  exact ⟨x,(real.2 _).mpr (fn0_function_l K xf),t,
    ⟨y,z,tx ▸ yx ▸ split x xf,ay ▸ zy ▸ split y yf,bz ▸ cz ▸ split z zf⟩,(read e i).mpr ⟨ew,rfl⟩⟩

#print axioms gh_inputs_unique
#print axioms gh_input_names
#print axioms gh_input_code
end UltimateL.Intro.RankMarker
