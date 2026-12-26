import UltimateL_WoodinGHUnionUniversal

/-! Internal well-foundedness by diagonal subset tests on the real names of binary relations. -/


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


def GhUnionGood (R G H p : M.Domain) : Prop :=
  ∀ d, M.mem d R → (∃ a, M.mem a R ∧ GhUnionRel (M:=M) G H d a a) →
    ∃ b, M.mem b R ∧ GhUnionRel (M:=M) G H d b b ∧
      ∀ c, M.mem c R → GhUnionRel (M:=M) G H d c c → ¬ GhUnionRel (M:=M) G H p c b

include real ad dc th in
set_option maxHeartbeats 1900000 in
theorem gh_union_good_pc (pr : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G H))
    {u} (hu : GhRealName (M:=M) w u) :
    GhPointclass Z w R θ (fun x => GhUnionGood (M:=M) R G H (u x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  unfold GhUnionGood
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th
  · apply gh_pc_ex Z real ad dc th co
    exact pr (gh_real_comp Z real co.2.1 co.1) co.2.1 co.2.1
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_and Z real ad dc th
  · exact pr (gh_real_comp Z real co.2.1 co.1) co.2.1 co.2.1
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th
  · have h := pr (gh_real_comp Z real (gh_real_comp Z real co.2.1 co.1) co.1) co.2.1 co.2.1
    exact h
  apply gh_pc_not Z real ad dc th
  have h := pr (gh_real_comp Z real (gh_real_comp Z real (gh_real_comp Z real hu co.1) co.1) co.1)
    co.2.1 (gh_real_comp Z real co.2.1 co.1)
  exact h

set_option maxHeartbeats 2900000 in
theorem gh_union_good_iff (pr : M.IsCartesianProduct J W κ κ) (py : M.IsPowerSetOf Y W)
    (gf : M.IsSetFunctionFromTo J G R κ) (go : M.IsSetSurjectiveOnto J G R κ)
    (hf : M.IsSetFunctionFromTo J H R Y) (ho : M.IsSetSurjectiveOnto J H R Y)
    (pp : Rd_entry_d p P H) :
    GhUnionGood (M:=M) R G H p ↔ Wf_rel_d κ P := by
  constructor
  · intro good A sub ne
    obtain ⟨i,ia⟩ := ne
    obtainₛ D,bd,read := ⟪k,l ∈ κ | k ∈ A⟫ using J
    have dy : M.mem D Y := by
      apply (py _).mpr
      intro t ht
      obtain ⟨a,b,pair⟩ := bd.1 t ht
      obtain ⟨ak,bk⟩ := bd.2 a b ⟨t,pair,ht⟩
      exact (pr t).mpr ⟨a,ak,b,bk,pair⟩
    obtain ⟨d,dr,dd⟩ := ho D dy
    obtain ⟨a,ar,ai⟩ := go i (sub i ia)
    obtain ⟨b,br,db,min⟩ := good d dr ⟨a,ar,(gh_union_rel_iff Z gf hf dd ai ai).mpr
      ((read _ _).mpr ⟨sub _ ia,sub _ ia,ia⟩)⟩
    obtain ⟨j,jk,bj⟩ := gf.2.2 _ br
    refine ⟨j,((read _ _).mp ((gh_union_rel_iff Z gf hf dd bj bj).mp db)).2.2,?_⟩
    intro k ka kj
    obtain ⟨c,cr,ck⟩ := go k (sub _ ka)
    exact min c cr ((gh_union_rel_iff Z gf hf dd ck ck).mpr
      ((read _ _).mpr ⟨sub _ ka,sub _ ka,ka⟩)) ((gh_union_rel_iff Z gf hf pp ck bj).mpr kj)
  intro wf d dr hit
  obtain ⟨a,ar,da⟩ := hit
  obtain ⟨i,ik,ai⟩ := gf.2.2 _ ar
  obtain ⟨D,_,dd⟩ := hf.2.2 _ dr
  obtainₛ A,read := ⟪k ∈ κ | rd_entry0_sat_l(k,k,D)⟫
  obtain ⟨j,ja,min⟩ := wf A (fun _ h => ((read _).mp h).1)
    ⟨i,(read _).mpr ⟨ik,(gh_union_rel_iff Z gf hf dd ai ai).mp da⟩⟩
  obtain ⟨jk,jj⟩ := (read _).mp ja
  obtain ⟨b,br,bj⟩ := go j jk
  refine ⟨b,br,(gh_union_rel_iff Z gf hf dd bj bj).mpr jj,?_⟩
  intro c cr dc' pc
  obtain ⟨k,kk,ck⟩ := gf.2.2 _ cr
  exact min k ((read _).mpr ⟨kk,(gh_union_rel_iff Z gf hf dd ck ck).mp dc'⟩)
    ((gh_union_rel_iff Z gf hf pp ck bj).mp pc)

#print axioms gh_union_good_pc
#print axioms gh_union_good_iff
end UltimateL.Intro.RankMarker
