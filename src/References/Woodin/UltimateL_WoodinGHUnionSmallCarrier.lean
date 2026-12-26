import UltimateL_WoodinGHUnionOrdinals

/-! All transitive sets enumerated by a presented ordinal have a two-sided quotient code. Pull back the literal membership relation on the enumerating ordinals using the coding lemma. -/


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

include real idx ad dc th in
set_option maxHeartbeats 3200000 in
theorem gh_union_small_quotient (oh : M.IsOrdinal η) (ne : ∃ i, M.mem i η)
    (norm : GhPresentedNorm Z w R θ η) (tr : M.TransitiveSet T)
    (hf : M.IsSetFunctionFromTo J H η T) (ho : M.IsSetSurjectiveOnto J H η T) :
    GhSCSQuotient Z w R f g T := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtainₛ G,gf,read := ⟪H ∘ F⟫ via fn, hf
  have go : M.IsSetSurjectiveOnto J G R T := by
    intro u ut
    obtain ⟨i,ih,iu⟩ := ho u ut
    obtain ⟨a,ar,ai⟩ := onto i ih
    exact ⟨a,ar,(read _ _).mpr ⟨ar,i,ai,iu⟩⟩
  obtainₛ E,_e,rel := ⟪i,j ∈ η | ∃ u v, rd_entry0_sat_l(i,u,H) ∧ rd_entry0_sat_l(j,v,H) ∧ u ∈ v⟫ using J
  let edge a b := ∃ i j, Rd_entry_d a i F ∧ Rd_entry_d b j F ∧ Rd_entry_d i j E
  have pr : GhBinaryTest Z w R θ edge := gh_norm_binary_relation Z real ad dc th oh ne fn onto @cmp E
  apply gh_union_of_binary Z real idx ad dc th tr gf go (test:=edge) @pr
  intro a b u v au bv
  constructor
  · rintro ⟨i,j,ai,bj,ij⟩
    obtain ⟨_,_,m,n,im,jn,mn⟩ := (rel i j).mp ij
    obtain rfl := gf.1.2 _ _ _ au ((read _ _).mpr ⟨fn.input_mem_of_pairMember ai,i,ai,im⟩)
    obtain rfl := gf.1.2 _ _ _ bv ((read _ _).mpr ⟨fn.input_mem_of_pairMember bj,j,bj,jn⟩)
    exact mn
  intro uv
  obtain ⟨_,i,ai,iu⟩ := (read _ _).mp au
  obtain ⟨_,j,bj,jv⟩ := (read _ _).mp bv
  exact ⟨i,j,ai,bj,(rel _ _).mpr
    ⟨fn.output_mem_of_pairMember ai,fn.output_mem_of_pairMember bj,u,v,iu,jv,uv⟩⟩

include Z in
set_option maxHeartbeats 1600000 in
theorem gh_union_extend_onto (su : M.SuccessorOf η κ) (st : M.SuccessorOf V T)
    (hf : M.IsSetFunctionFromTo J H κ T) (ho : M.IsSetSurjectiveOnto J H κ T) :
    ∃ G, M.IsSetFunctionFromTo J G η V ∧ M.IsSetSurjectiveOnto J G η V := by
  have nk := KP.mem_irrefl_d K κ
  obtainₛ (point) G,gf,read := ⟪i ∈ η ↦ u ∈ V |
    (i ∈ κ ∧ rd_entry0_sat_l(i,u,H)) ∨ (GhEqual(i,κ) ∧ GhEqual(u,T))⟫ using J
  case value =>
    intro i ih
    rcases (su i).mp ih with ik|same
    · obtain ⟨u,ut,iu⟩ := hf.2.2 i ik
      refine ⟨u,(st u).mpr (.inl ut),.inl ⟨ik,iu⟩,?_⟩
      rintro v (⟨_,iv⟩|⟨eq,_⟩)
      · exact hf.1.2 _ _ _ iu iv
      exact (nk (eq ▸ ik)).elim
    obtain rfl := Z.1.eq_of_same_members _ _ same
    refine ⟨T,st.predecessor_mem,.inr ⟨rfl,rfl⟩,?_⟩
    rintro v (⟨ik,_⟩|⟨_,eq⟩)
    · exact (nk ik).elim
    exact eq.symm
  refine ⟨G,gf,?_⟩
  intro u uv
  rcases (st u).mp uv with ut|same
  · obtain ⟨i,ik,iu⟩ := ho u ut
    have ih := (su i).mpr (.inl ik)
    exact ⟨i,ih,(read _ _).mpr ⟨ih,.inl ⟨ik,iu⟩⟩⟩
  obtain rfl := Z.1.eq_of_same_members _ _ same
  exact ⟨κ,su.predecessor_mem,(read _ _).mpr ⟨su.predecessor_mem,.inr ⟨rfl,rfl⟩⟩⟩

include real idx ad dc th un in
theorem gh_union_small_transitive (ok : M.IsOrdinal κ) (ku : M.mem κ U)
    (tr : M.TransitiveSet T) (hf : M.IsSetFunctionFromTo J H κ T) (ho : M.IsSetSurjectiveOnto J H κ T) :
    M.mem T U := by
  obtain ⟨η,oh,su⟩ := KP.ordinal_successor_l K ok
  obtain ⟨V,st⟩ := KP.exists_successor K T
  obtain ⟨G,gf,go⟩ := gh_union_extend_onto Z su st hf ho
  have tv : M.TransitiveSet V := by
    intro a av b ba
    apply (st b).mpr
    left
    rcases (st a).mp av with at'|same
    · exact tr a at' b ba
    exact (same b).mp ba
  exact (un T).mpr ⟨V,st.predecessor_mem,gh_union_small_quotient Z real idx ad dc th oh
    ⟨κ,su.predecessor_mem⟩ (gh_union_successor_norm Z real idx ad dc th un ok su ku) tv gf go⟩

#print axioms gh_union_small_quotient
#print axioms gh_union_extend_onto
#print axioms gh_union_small_transitive
end UltimateL.Intro.RankMarker
