import UltimateL_WoodinGHHfCover

/-! One real marks precisely the labels of a given subset. Recover the set
by bounded separation in a true Jensen level containing the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

set_option maxHeartbeats 2400000 in
theorem gh_hf_subset (real : Baire_d J w R) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (rc : M.mem R C)
    (bc : M.mem B C) (rb : Rd_closed_d B) (wb : M.MemberSubset w B)
    (tc : M.mem T C) (space : Fseq_space_d J w w T) (ec : M.mem E C) (num : Gs_index_d w T E)
    (rank : V_d J w V) (sub : M.MemberSubset X V) : M.mem X C := by
  have hw := real.1
  have trans := ja_transitive_l S P₀ tr lev.2
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨d,suc,dw⟩ := hw.1.2 o ow
  have ne : o ≠ d := by
    intro eq
    subst d
    exact KP.mem_irrefl_d K o suc.predecessor_mem
  obtainₛ A,mark := ⟪k ∈ w | ∃ x ∈ X, GhHfLabel(w,T,E,B,o,x,k)⟫
  obtain ⟨r,rf,bits⟩ := gh_hf_bits Z ow dw ne w A
  have rr := (real.2 r).mpr rf
  let ψ : Delta0UnarySchema 6 := {
    code := closedₛ ghHfMark_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ gh_hf_mark_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,T,E,B,o,r].get i,fun _ => w⟩
  have params : ∀ i, M.mem (ρ.bound i) C :=
    Fin.cases wc (Fin.cases tc (Fin.cases ec (Fin.cases bc (Fin.cases (trans w wc o ow)
      (Fin.cases (trans R rc r rr) (fun i => i.elim0))))))
  obtain ⟨P,pc,law⟩ := plain_jensen_limit_separation Z lim tr lev bc ψ ρ params
  have eq : P = X := by
    apply Z.1.eq_of_same_members
    intro x
    have val : M.mem x P ↔ M.mem x B ∧ GhHfMark w T E B o r x := by
      rw [law]
      simp only [ψ,schema_eval,ghHfMark_sat_l Z.1]
      rfl
    rw [val]
    constructor
    · rintro ⟨_,k,kw,ko,hx⟩
      obtain ⟨_,y,yx,hy⟩ := (mark k).mp ((bits k kw).mpr ko)
      exact gh_hf_unique Z hw num hy hx ▸ yx
    intro xx
    obtain ⟨k,kw,hx⟩ := gh_hf_cover Z hw space num ow dw ne rank rb (wb o ow) (sub x xx)
    exact ⟨gh_hf_inside Z hw rank rb (wb o ow) x (sub x xx),k,kw,
      (bits k kw).mp ((mark k).mpr ⟨kw,x,xx,hx⟩),hx⟩
  exact eq ▸ pc

#print axioms gh_hf_subset
end UltimateL.Intro.RankMarker
