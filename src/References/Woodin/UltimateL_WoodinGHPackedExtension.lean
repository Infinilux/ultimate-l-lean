import UltimateL_WoodinGHImageResponses

/-! Append one last real to a packed internal prefix. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {ω R f g : M.Domain} (real : Baire_d J ω R)

variable (idx : Kc_index_d J ω f g)
include real idx in
theorem gh_packed_extend {m c p : M.Domain} (mw : M.mem m ω) (cr : M.mem c R)
    (pr : M.mem p R) :
    ∃ d, M.mem d R ∧ GhPackedRow ω f g d m p ∧
      ∀ i, M.mem i m → ∀ x, GhPackedRow ω f g c i x → GhPackedRow ω f g d i x := by
  obtain ⟨C,cf,read⟩ := gh_decode_packed_chart Z real idx
    (fn0_of_function_l K ((real.2 c).mp cr))
  obtainₛ (point) D,df,write := ⟪i ∈ ω ↦ x ∈ R | (i ∈ m ∧ rd_entry0_sat_l(i,x,C)) ∨
    (¬ i ∈ m ∧ GhEqual(x,p))⟫ using J
  case value =>
    intro i iw
    by_cases im : M.mem i m
    · obtain ⟨x,xr,ix⟩ := cf.2.2 i iw
      refine ⟨x,xr,.inl ⟨im,ix⟩,?_⟩
      rintro y (⟨_,iy⟩|⟨no,_⟩)
      · exact cf.1.2 _ _ _ ix iy
      · exact (no im).elim
    · refine ⟨p,pr,.inr ⟨im,rfl⟩,?_⟩
      rintro y (⟨yes,_⟩|⟨_,eq⟩)
      · exact (im yes).elim
      · exact eq.symm
  obtain ⟨d,dr,out⟩ := gh_encode_packed_chart Z real idx df
  refine ⟨d,dr,((out m p).mp ((write m p).mpr ⟨mw,.inr ⟨KP.mem_irrefl_d K m,rfl⟩⟩)).2,?_⟩
  intro i im x h
  have iw := real.1.transitive K m mw i im
  exact ((out i x).mp ((write i x).mpr ⟨iw,.inl ⟨im,(read i x).mpr ⟨iw,h⟩⟩⟩)).2

include Z in
theorem gh_succ_below {i j n m : M.Domain} (on' : M.IsOrdinal n)
    (lt : M.mem i n) (a : M.SuccessorOf j i) (b : M.SuccessorOf m n) : M.mem j m := by
  rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (on'.mem lt) a) on' with eq|h|h
  · exact eq.symm ▸ b.predecessor_mem
  · exact (b j).mpr (.inl h)
  · rcases (a n).mp h with ni|eq
    · exact (KP.mem_irrefl_d K n (on'.transitive i lt n ni)).elim
    · exact (KP.mem_irrefl_d K n ((Z.1.eq_of_same_members _ _ eq).symm ▸ lt)).elim

#print axioms gh_packed_extend
#print axioms gh_succ_below
end UltimateL.Intro.RankMarker
