import UltimateL_WoodinGHUnionPower

/-! Use an internal injection of the square into the ordinal to name every binary relation. Its two coordinate projections are fixed relations on the ordinal. -/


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

def GhUnionCoord (G D a b : M.Domain) : Prop :=
  ∃ i j, Rd_entry_d a i G ∧ Rd_entry_d b j G ∧ Rd_entry_d i j D

def GhUnionRel (G H p x y : M.Domain) : Prop :=
  ∃ E i j, Rd_entry_d p E H ∧ Rd_entry_d x i G ∧ Rd_entry_d y j G ∧ Rd_entry_d i j E

theorem gh_union_rel_iff (gf : M.IsSetFunctionFromTo J G R κ)
    (hf : M.IsSetFunctionFromTo J H R Y) (pe : Rd_entry_d p E H)
    (xi : Rd_entry_d x i G) (yj : Rd_entry_d y j G) :
    GhUnionRel (M:=M) G H p x y ↔ Rd_entry_d i j E := by
  constructor
  · rintro ⟨D,u,v,pd,xu,yv,uv⟩
    obtain rfl := hf.1.2 _ _ _ pe pd
    obtain rfl := gf.1.2 _ _ _ xi xu
    obtain rfl := gf.1.2 _ _ _ yj yv
    exact uv
  exact fun ij => ⟨E,i,j,pe,xi,yj,ij⟩

include Z in
set_option maxHeartbeats 2600000 in
theorem gh_union_relation_names (px : M.IsPowerSetOf X κ) (py : M.IsPowerSetOf Y W)
    (lf : M.IsSetFunctionFromTo J L R X) (lo : M.IsSetSurjectiveOnto J L R X)
    (inj : M.IsSetInjectionFromTo J I W κ) :
    ∃ H, M.IsSetFunctionFromTo J H R Y ∧ M.IsSetSurjectiveOnto J H R Y ∧
      ∀ p E A t k, Rd_entry_d p E H → Rd_entry_d p A L → Rd_entry_d t k I →
        (M.mem t E ↔ M.mem k A) := by
  obtainₛ (point) H,hf,read := ⟪p ∈ R ↦ E ∈ Y | ∀ t, t ∈ E ↔ t ∈ W ∧
    ∃ k A, rd_entry0_sat_l(t,k,I) ∧ rd_entry0_sat_l(p,A,L) ∧ k ∈ A⟫ using J
  case value =>
    intro p _
    obtainₛ E,hit := ⟪t ∈ W | ∃ k A, rd_entry0_sat_l(t,k,I) ∧ rd_entry0_sat_l(p,A,L) ∧ k ∈ A⟫
    exact ⟨E,(py _).mpr (fun _ h => ((hit _).mp h).1),hit,fun D eq =>
      Z.1.eq_of_same_members _ _ fun t => (hit t).trans (eq t).symm⟩
  refine ⟨H,hf,?_,?_⟩
  · intro E ey
    have ew := (py E).mp ey
    obtainₛ A,hit := ⟪k ∈ κ | ∃ t ∈ E, rd_entry0_sat_l(t,k,I)⟫
    obtain ⟨p,pr,pa⟩ := lo A ((px A).mpr (fun _ h => ((hit _).mp h).1))
    refine ⟨p,pr,(read p E).mpr ⟨pr,?_⟩⟩
    intro t
    constructor
    · intro te
      obtain ⟨k,kk,tk⟩ := inj.1.2.2 _ (ew _ te)
      exact ⟨ew t te,k,A,tk,pa,(hit _).mpr ⟨kk,t,te,tk⟩⟩
    rintro ⟨_,k,B,tk,pb,kb⟩
    obtain rfl := lf.1.2 _ _ _ pa pb
    obtain ⟨_,s,se,sk⟩ := (hit k).mp kb
    exact inj.2 _ _ _ sk tk ▸ se
  intro p E A t k pe pa tk
  rw [((read _ _).mp pe).2 t]
  constructor
  · rintro ⟨_,j,B,tj,pb,jb⟩
    obtain rfl := lf.1.2 _ _ _ pa pb
    obtain rfl := inj.1.1.2 _ _ _ tk tj
    exact jb
  exact fun ka => ⟨inj.1.input_mem_of_pairMember tk,k,A,tk,pa,ka⟩

#print axioms gh_union_rel_iff
#print axioms gh_union_relation_names
end UltimateL.Intro.RankMarker
