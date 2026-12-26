import UltimateL_WoodinGHUnionDegreeLimit

/-! The length of the first failed ordinal union, if it exists, is exactly the cofinality of the quotient height. -/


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

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include real idx ad dc th un height card in
set_option maxHeartbeats 2400000 in
theorem gh_union_cofinal_lower (cof : GhUnionCofinal Z w R θ κ W) (cf : M.IsCofinality J ν δ) :
    ¬ M.mem κ ν := by
  intro kn
  obtainₛ V,uv := ⟪κ ∪ δ⟫
  obtainₛ P,_rel,read := ⟪i,b ∈ V | ∃ A, GhIndexCell(R,W,i,A) ∧
    ∀ η, GhUnionLength(w,R,A,η) → η ⊆ b⟫ using J
  have all i (ik : M.mem i κ) : ∃ b, M.mem b δ ∧ Rd_entry_d i b P := by
    obtain ⟨A,cell⟩ := gh_index_cell Z R W i
    obtain ⟨β,bd,bound⟩ := gh_union_degree_bound Z real idx ad dc th un height card (cof.1 i ik A cell)
    exact ⟨β,bd,(read _ _).mpr ⟨(uv _).mpr (.inl ik),(uv _).mpr (.inr bd),A,cell,bound⟩⟩
  have lim := gh_union_height_limit Z real idx ad dc th un height card
  obtain ⟨F,ff,choice⟩ := gh_play_choice Z card.1 lim.2.1 κ all
  have fn := fn0_function_l K ff
  obtainₛ X,ran := ⟪ranₛ(F)⟫ via fn
  obtain ⟨b,bd,upper⟩ := (cf.range_bounded_of_domain_mem Z J kn fn ran).exists_bound
  obtain ⟨i,ik,A,cell,η,len,be⟩ := gh_union_degree_high Z real idx ad dc th un height cof bd
  obtain ⟨β,_,ib⟩ := fn.2.2 i ik
  obtain ⟨_,_,B,cell',bound⟩ := (read _ _).mp (choice i ik β ib)
  obtain rfl := Z.1.eq_of_same_members A B fun x => (cell x).trans (cell' x).symm
  have lt := bound η len b be
  rcases upper β ((ran β).mpr ⟨i,ib⟩) with eq|sm
  · exact KP.mem_irrefl_d K b (eq ▸ lt)
  exact KP.mem_irrefl_d K b ((card.1.mem bd).transitive _ sm b lt)

include real idx ad dc th un height card ok small bad in
set_option maxHeartbeats 3000000 in
theorem gh_union_cofinal_upper (cof : GhUnionCofinal Z w R θ κ W)
    (kd : M.mem κ δ) (cf : M.IsCofinality J ν δ) : ¬ M.mem ν κ := by
  intro nk
  obtain ⟨Q,seq⟩ := cf.2.1
  have fn := seq.isSetFunctionFromTo
  obtainₛ V,uv := ⟪ν ∪ κ⟫
  obtainₛ P,_rel,read := ⟪j,i ∈ V | ∃ b ∈ δ, rd_entry0_sat_l(j,b,Q) ∧
    ∃ A, GhIndexCell(R,W,i,A) ∧ ∃ η, GhUnionLength(w,R,A,η) ∧ b ∈ η⟫ using J
  have all j (jn : M.mem j ν) : ∃ i, M.mem i κ ∧ Rd_entry_d j i P := by
    obtain ⟨b,bd,jb⟩ := fn.2.2 j jn
    obtain ⟨i,ik,A,cell,η,len,be⟩ := gh_union_degree_high Z real idx ad dc th un height cof bd
    exact ⟨i,ik,(read _ _).mpr ⟨(uv _).mpr (.inl jn),(uv _).mpr (.inr ik),b,bd,jb,A,cell,η,len,be⟩⟩
  obtain ⟨F,ff,choice⟩ := gh_play_choice Z ok ⟨ν,nk⟩ ν all
  obtain ⟨s,sk,below⟩ := gh_exit_short_bound Z real ad dc th ok small bad nk (fn0_function_l K ff)
  obtain ⟨X,ran,high⟩ := seq.2.2.1.2.2
  have above b (bd : M.mem b δ) : ∃ i, M.mem i s ∧ ∃ A, GhIndexCell (M:=M) R W i A ∧
      ∃ η, GhUnionLength Z w R A η ∧ M.mem b η := by
    obtain ⟨v,vx,bv⟩ := (high b).mp bd
    obtain ⟨j,jv⟩ := (ran v).mp vx
    have jn := fn.input_mem_of_pairMember jv
    obtain ⟨i,_,ji⟩ := ff.2.1 j jn
    obtain ⟨_,_,u,_,ju,A,cell,η,len,ue⟩ := (read _ _).mp (choice _ jn _ ji)
    obtain rfl := fn.1.2 _ _ _ jv ju
    exact ⟨i,below _ _ ji,A,cell,η,len,len.1.transitive _ ue b bv⟩
  obtain ⟨i,is',_⟩ := above κ kd
  have norm := (gh_union_norm_iff Z real idx ad dc th un (ok.mem sk) ⟨i,is'⟩).mp
    ((height s).mp (card.1.transitive _ kd s sk)).1
  obtain ⟨B,pres,top⟩ := gh_union_bound_from_closed Z real idx ad dc th (ok.mem sk) norm
    (small s sk) (W:=W) (fun j js => cof.1 _ (ok.transitive s sk j js))
  obtain ⟨β,bd,upper⟩ := gh_union_degree_bound Z real idx ad dc th un height card pres
  obtain ⟨j,js,A,cell,η,len,be⟩ := above β bd
  exact KP.mem_irrefl_d K β (upper _ (gh_union_length_mono Z real (top _ js A cell) len) β be)

include real idx ad dc th un height card ok small bad in
theorem gh_union_exit_cofinality : M.IsCofinality J κ δ := by
  rcases gh_union_first_dichotomy Z real idx ad dc th un height card ok small bad with eq|⟨kd,W,cof⟩
  · subst δ
    exact gh_exit_regular Z real ad dc th ok small bad
  obtain ⟨ν,cf⟩ := ZF.cofinality_exists_l J Z (gh_union_height_limit Z real idx ad dc th un height card)
  rcases KP.ordinal_trichotomy_l K ok cf.1.1 with e|kn|nk
  · exact e.symm ▸ cf
  · exact (gh_union_cofinal_lower Z real idx ad dc th un height card cof cf kn).elim
  exact (gh_union_cofinal_upper Z real idx ad dc th un height card ok small bad cof kd cf nk).elim

#print axioms gh_union_cofinal_lower
#print axioms gh_union_cofinal_upper
#print axioms gh_union_exit_cofinality
end UltimateL.Intro.RankMarker
