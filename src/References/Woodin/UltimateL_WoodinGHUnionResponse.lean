import UltimateL_WoodinGHUnionCofinalityLaw
import UltimateL_WoodinGHTotalResponses
import UltimateL_WoodinGHJumpLength

/-! Totalize the projective evaluation relation pointwise while keeping every continuous map represented. -/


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

include real ad dc th in
set_option maxHeartbeats 3200000 in
theorem gh_union_total_responses :
    ∃ L, GhResponses (M:=M) w R L ∧ GhTotalResponses (M:=M) R L ∧ GhResponseTest Z w R θ L := by
  have top := gh_pc_unconditional_top Z real ad dc th
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨T,rep,ev⟩ := gh_pc_responses Z real ad dc th top
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ W,rw := ⟪X ∪ R⟫
  obtainₛ L,_rel,read := ⟪q,v ∈ W | ∃ c ∈ R, ∃ p ∈ R,
    kpair0_sat_l(q,c,p) ∧ GhDefaultResponse(R,T,c,p,v)⟫ using J
  have law c (cr : M.mem c R) p (pr : M.mem p R) v (vr : M.mem v R) :
      GhRun (M := M) L c p v ↔ GhDefaultResponse (M := M) R T c p v := by
    constructor
    · rintro ⟨q,cp,qv⟩
      obtain ⟨_,_,_,_,_,_,d,h⟩ := (read q v).mp qv
      obtain ⟨rfl,rfl⟩ := J.injective cp d
      exact h
    · intro h
      obtain ⟨q,cp⟩ := J.total c p
      exact ⟨q,cp,(read q v).mpr ⟨(rw q).mpr (.inl ((prod q).mpr ⟨c,cr,p,pr,cp⟩)),
        (rw v).mpr (.inr vr),c,cr,p,pr,cp,h⟩⟩
  have total : GhTotalResponses (M := M) R L := by
    intro c cr p pr
    by_cases yes : ∃ v, M.mem v R ∧ GhSingleResponse (M := M) R T c p v
    · obtain ⟨v,vr,h⟩ := yes
      refine ⟨v,vr,(law c cr p pr v vr).mpr (.inl h),fun u ur hu => ?_⟩
      rcases (law c cr p pr u ur).mp hu with k|k
      · exact k.2 v vr h.1
      exact (k.2 ⟨v,vr,h⟩).elim
    · refine ⟨c,cr,(law c cr p pr c cr).mpr (.inr ⟨rfl,yes⟩),fun u ur hu => ?_⟩
      exact ((law c cr p pr u ur).mp hu).elim (fun k => (yes ⟨u,ur,k⟩).elim)
        (fun k => k.1.symm)
  have single : GhUnionTriple Z w R θ (GhSingleResponse (M:=M) R T) := by
    intro a b c na nb nc
    unfold GhSingleResponse
    apply gh_pc_and Z real ad dc th (ev na nb nc)
    apply gh_pc_all Z real ad dc th co
    exact gh_pc_imp Z real ad dc th (ev (gh_real_comp Z real na co.1) (gh_real_comp Z real nb co.1) co.2.1)
      (gh_pc_eq Z real ad dc th top co.2.1 (gh_real_comp Z real nc co.1))
  have test : GhResponseTest Z w R θ L := by
    intro a b c na nb nc
    have pc := gh_pc_ex Z real ad dc th co (body:=fun x u => GhSingleResponse (M:=M) R T (a x) (b x) u)
      (single (gh_real_comp Z real na co.1) (gh_real_comp Z real nb co.1) co.2.1)
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th (single na nb nc)
      (gh_pc_and Z real ad dc th (gh_pc_eq Z real ad dc th top nc na) (gh_pc_not Z real ad dc th pc)))
    intro x xf
    have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
    exact (law _ (rr (na.2.2 x xf)) _ (rr (nb.2.2 x xf)) _ (rr (nc.2.2 x xf))).symm
  refine ⟨L,?_,total,@test⟩
  intro f mf
  obtain ⟨c,cr,h⟩ := rep f mf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  have forward u (ur : M.mem u R) (xu : Rd_entry_d x u f) : GhRun (M := M) L c x u :=
    (law c cr x xr u ur).mpr (.inl ⟨(h x u xr ur).mpr xu,fun v vr e =>
      (fn0_function_l K mf.1).1.2 x v u ((h x v xr vr).mp e) xu⟩)
  refine ⟨fun hit => ?_,forward y yr⟩
  obtain ⟨u,ur,xu⟩ := mf.1.2.1 x xr
  obtain ⟨_,_,_,unique⟩ := total c cr x xr
  exact ((unique u ur (forward u ur xu)).symm.trans (unique y yr hit)) ▸ xu

#print axioms gh_union_total_responses
end UltimateL.Intro.RankMarker
