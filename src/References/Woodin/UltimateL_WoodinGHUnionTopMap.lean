import UltimateL_WoodinGHUnionNames

/-! Truncate a name map at an actual ordinal in its range. All remaining names, including the given name of the ordinal, take the single new maximum value. -/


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

include Z in
set_option maxHeartbeats 2200000 in
theorem gh_union_top_map (ok : M.IsOrdinal κ) (su : M.SuccessorOf η κ)
    (wc : Wc_map_d R P T F) (ek : Rd_entry_d e κ F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) :
    ∃ G, M.IsSetFunctionFromTo J G R η ∧ M.IsSetSurjectiveOnto J G R η ∧
      ∀ a b, M.mem a R → M.mem b R → (GhRankLt (M:=M) η G a b ↔
        Rd_entry_d a e P ∧ (Rd_entry_d b e P → Rd_entry_d a b P)) := by
  have fn := fn0_function_l K wc.function
  have er := fn.input_mem_of_pairMember ek
  have kt := fn.output_mem_of_pairMember ek
  have never : ¬ Rd_entry_d e e P := fun h =>
    KP.mem_irrefl_d K κ ((edge _ _ _ _ ek ek).mp h)
  have sub : M.MemberSubset κ η := fun i h => (su i).mpr (.inl h)
  obtainₛ (point) G,gf,read := ⟪a ∈ R ↦ i ∈ η |
    (i ∈ κ ∧ rd_entry0_sat_l(a,i,F)) ∨ (GhEqual(i,κ) ∧ ¬ rd_entry0_sat_l(a,e,P))⟫ using J
  case value =>
    intro a ar
    obtain ⟨i,_,ai⟩ := fn.2.2 a ar
    by_cases ik : M.mem i κ
    · refine ⟨i,sub i ik,.inl ⟨ik,ai⟩,?_⟩
      rintro j (⟨_,aj⟩|⟨_,no⟩)
      · exact fn.1.2 _ _ _ ai aj
      exact (no ((edge _ _ _ _ ai ek).mpr ik)).elim
    refine ⟨κ,su.predecessor_mem,.inr ⟨rfl,fun h => ik ((edge _ _ _ _ ai ek).mp h)⟩,?_⟩
    rintro j (⟨jk,aj⟩|⟨eq,_⟩)
    · exact (ik (fn.1.2 _ _ _ ai aj ▸ jk)).elim
    exact eq.symm
  refine ⟨G,gf,?_,?_⟩
  · intro i ih
    rcases (su i).mp ih with ik|same
    · obtain ⟨a,ar,ai⟩ := wc.onto i (wc.transitive κ kt i ik)
      exact ⟨a,ar,(read _ _).mpr ⟨ar,.inl ⟨ik,ai⟩⟩⟩
    obtain rfl := Z.1.eq_of_same_members _ _ same
    exact ⟨e,er,(read _ _).mpr ⟨er,.inr ⟨rfl,never⟩⟩⟩
  intro a b ar br
  constructor
  · rintro ⟨i,_,ai,j,jh,bj,ij⟩
    have ik : M.mem i κ := by
      rcases (su j).mp jh with jk|eq
      · exact ok.transitive j jk i ij
      exact (eq i).mp ij
    have av : Rd_entry_d a i F := by
      rcases ((read _ _).mp ai).2 with h|⟨eq,_⟩
      · exact h.2
      exact (KP.mem_irrefl_d K κ (eq ▸ ik)).elim
    refine ⟨(edge _ _ _ _ av ek).mpr ik,fun be => ?_⟩
    rcases ((read _ _).mp bj).2 with ⟨_,bv⟩|⟨_,no⟩
    · exact (edge _ _ _ _ av bv).mpr ij
    exact (no be).elim
  rintro ⟨ae,imp⟩
  obtain ⟨i,_,ai⟩ := fn.2.2 a ar
  have ik := (edge _ _ _ _ ai ek).mp ae
  refine ⟨i,sub i ik,(read _ _).mpr ⟨ar,.inl ⟨ik,ai⟩⟩,?_⟩
  by_cases be : Rd_entry_d b e P
  · obtain ⟨j,_,bj⟩ := fn.2.2 b br
    have jk := (edge _ _ _ _ bj ek).mp be
    exact ⟨j,sub j jk,(read _ _).mpr ⟨br,.inl ⟨jk,bj⟩⟩,(edge _ _ _ _ ai bj).mp (imp be)⟩
  exact ⟨κ,su.predecessor_mem,(read _ _).mpr ⟨br,.inr ⟨rfl,be⟩⟩,ik⟩

#print axioms gh_union_top_map
end UltimateL.Intro.RankMarker
