import UltimateL_WoodinGHUnionCountOrdinal

/-! The same ordinal below the ambient omega-one bounds the omega-ones of all full submodels whose reals are covered. No choice of a family of models and no external well-foundedness are required. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


include real in
set_option maxHeartbeats 2000000 in
theorem gh_union_omega_one_bound (dr : M.MemberSubset D R)
    (small : M.CardinalLessOrEqual J D w) (hart : M.IsHartogsNumber J κ w) :
    ∃ i, M.mem i κ ∧ ∀ {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
      (v p a : L.Domain), Baire_d (kp_pair_l (ZF.modelsKP W)) v p →
        (∀ y, L.mem y p → M.mem (e.map y) D) →
        L.IsHartogsNumber (kp_pair_l (ZF.modelsKP W)) a v → M.MemberSubset (e.map a) i := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨F,fn,_,law⟩ := gh_countable_ordinal_norm Z real zero zw idx hart
  obtain ⟨i,ik,miss⟩ := gh_union_count_omits Z real hart fn dr small
  have oi := hart.1.mem ik
  refine ⟨i,ik,?_⟩
  intro L W e v p a lo cover ha
  have oa := image_ordinal_l e.map e.inj e.full W.1 (fun _ => KP.mem_minimal_exists_d K) ha.1
  rcases KP.ordinal_trichotomy_l K oa oi with eq|lt|gt
  · exact fun _ h => eq ▸ h
  · exact oi.transitive.memberSubset lt
  obtain ⟨b,ba,rfl⟩ := (e.full a i).mp gt
  have ob := ha.1.mem ba
  obtain ⟨y,yp,nm⟩ :=
    gh_union_ordinal_name_up Z real idx zero W e lo ob ((ha.2 b ob).mp ba)
  have yd := cover y yp
  exact (miss (e.map y) yd ((law _ _).mpr ⟨dr _ yd,Or.inl nm⟩)).elim

#print axioms gh_union_omega_one_bound
end UltimateL.Intro.RankMarker
