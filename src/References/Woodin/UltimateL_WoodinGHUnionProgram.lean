import UltimateL_WoodinGHUnionResponse

/-! Realize arbitrary SCS tests by internal binary relations and close them under finite computation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

include real in
theorem gh_union_test_relation {test : M.Domain → M.Domain → Prop}
    (pc : GhBinaryTest Z w R θ test) :
    ∃ D, GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y D) ∧ ∀ x y, M.mem x R → M.mem y R →
      (Rd_entry_d x y D ↔ test x y) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨A,_,read⟩ := pc co.1 co.2.1
  obtainₛ D,_rel,get := ⟪x,y ∈ R | ∃ p ∈ R, GhSplit(w,p,x,y) ∧ p ∈ A⟫ using J
  have law x y (xr : M.mem x R) (yr : M.mem y R) : Rd_entry_d x y D ↔ test x y := by
    constructor
    · intro h
      obtain ⟨_,_,p,pr,sp,pa⟩ := (get _ _).mp h
      have pf := fn0_of_function_l K ((real.2 _).mp pr)
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ pf) sp
      exact (read _ pf).mp pa
    intro h
    obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr
    have pf := fn0_of_function_l K ((real.2 _).mp pr)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ pf) sp
    exact (get _ _).mpr ⟨xr,yr,p,pr,sp,(read _ pf).mpr h⟩
  refine ⟨D,?_,law⟩
  intro a b na nb
  apply gh_pc_congr Z (pc na nb)
  exact fun x xf => (law _ _ ((real.2 _).mpr (fn0_function_l K (na.2.2 x xf)))
    ((real.2 _).mpr (fn0_function_l K (nb.2.2 x xf)))).symm

include real ad dc th in
theorem gh_union_program {base edge : M.Domain → M.Domain → Prop}
    (bp : GhBinaryTest Z w R θ base) (ep : GhBinaryTest Z w R θ edge) :
    ∃ D, GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y D) ∧ ∀ x y, M.mem x R → M.mem y R →
      (Rd_entry_d x y D ↔ base x y ∨ ∃ t, M.mem t R ∧ edge x t ∧ Rd_entry_d t y D) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨B,pc,b⟩ := gh_union_test_relation Z real @bp
  obtain ⟨E,qc,e⟩ := gh_union_test_relation Z real @ep
  obtain ⟨D,law,test⟩ := gh_pc_program_rows Z real ad dc th co
    (gh_pc_unconditional_top Z real ad dc th) @pc @qc
  exact ⟨D,@test,fun x y xr yr => (law _ _ xr yr).trans (or_congr (b _ _ xr yr)
    (exists_congr fun t => and_congr_right fun tr => and_congr (e _ _ xr tr) Iff.rfl))⟩

#print axioms gh_union_test_relation
#print axioms gh_union_program
end UltimateL.Intro.RankMarker
