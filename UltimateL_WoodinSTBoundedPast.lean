import UltimateL_WoodinSTBoundedFibre

/-! The existing paired lexicographic comparison uses two scans.
For real/ordinal pairs both scans may be the identity.  Every
letter used in the prior comparison is then typed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTLetter / ghSTLetter_m (x t i b a) in M using Z.1 :=
  ⟪rd_entry0_sat_l(i,b,x) ∧ rd_entry0_sat_l(i,a,t)⟫

theorem gh_st_letter_delta {n} (x t i b a : Term n) : (ghSTLetter_m x t i b a).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

set_predicate GhSTPast / ghSTPast_m (w p x t y u j) in M using Z :=
  ⟪∀ i ∈ j, ∀ b ∈ w, ∀ a ∈ p, GhSTLetter(x,t,i,b,a) ↔ GhSTLetter(y,u,i,b,a)⟫

theorem gh_st_past_delta {n} (w p x t y u j : Term n) : (ghSTPast_m w p x t y u j).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.iff (gh_st_letter_delta ..) (gh_st_letter_delta ..))))

variable {w p x t y u i j b a I : M.Domain}
    (idn : ∀ i a, Rd_entry_d i a I ↔ M.mem i w ∧ i=a)
    (xf : Fn0_d w w x) (tf : Fn0_d w p t) (yf : Fn0_d w w y) (uf : Fn0_d w p u)

include idn xf in
theorem gh_st_letter :
    GhSTLetter (M:=M) x t i b a ↔ GhLetter (M:=M) I I x t i b a := by
  constructor
  · rintro ⟨ib,ia⟩
    obtain ⟨iw,bw⟩ := xf.bound_l ib
    exact ⟨i,b,(idn i i).mpr ⟨iw,rfl⟩,ib,(idn b b).mpr ⟨bw,rfl⟩,ia⟩
  rintro ⟨s,c,is',sc,cb,ia⟩
  obtain rfl := ((idn _ _).mp is').2
  obtain rfl := ((idn _ _).mp cb).2
  exact ⟨sc,ia⟩

include idn xf tf yf uf in
theorem gh_st_past :
    GhSTPast (M:=M) w p x t y u j ↔ GhPast (M:=M) I I x t y u j := by
  constructor
  · intro past i ij b a
    rw [← gh_st_letter idn xf,← gh_st_letter idn yf]
    exact ⟨fun hit => (past i ij b (xf.bound_l hit.1).2 a (tf.bound_l hit.2).2).mp hit,
      fun hit => (past i ij b (yf.bound_l hit.1).2 a (uf.bound_l hit.2).2).mpr hit⟩
  intro past i ij b _ a _
  exact (gh_st_letter idn xf).trans ((past i ij b a).trans (gh_st_letter idn yf).symm)

#print axioms gh_st_past_delta
#print axioms gh_st_past
end UltimateL.Intro.RankMarker
