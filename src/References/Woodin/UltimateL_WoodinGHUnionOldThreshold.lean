import UltimateL_WoodinGHUnionJump

/-! Exact alternatives for the old model, the least omitted degree and the original marked witness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

variable (dr : M.MemberSubset D R) (v : Seed (M:=M) D R V) (hv : ThetaAt Z v γ)
variable (first : ∀ Y, M.MemberSubset Y R →
    (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y))
variable (scs : ∀ Y, M.mem Y G ↔ GhTwoSuslin Z w R Y)
variable (old : Seed (M:=M) G R T) (ht : ThetaAt Z old η)


include un height card in
set_option maxHeartbeats 4300000 in
theorem gh_union_indexed_interval (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ G T, ∃ old : Seed (M:=M) G R T, (∀ Y, M.mem Y G ↔ GhTwoSuslin Z w R Y) ∧
    ∃ A S, ∃ point : GhPrincipalPoint Z R θ I x A S,
    ∃ D V, ∃ v : Seed (M:=M) D R V, M.MemberSubset D R ∧ ¬ GhPresented Z w R θ D ∧
      (∀ Y, M.MemberSubset Y R → (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y)) ∧
    ∃ α η γ, ThetaAt Z point.2.1 α ∧ ThetaAt Z old η ∧ ThetaAt Z v γ ∧
      M.mem δ γ ∧ M.MemberSubset δ η ∧ M.MemberSubset η γ ∧ M.MemberSubset γ α ∧
      (∀ B X, ∀ t : Seed (M:=M) B R X, ∀ ξ, ThetaAt Z t ξ → (M.mem δ ξ ↔ M.MemberSubset γ ξ)) ∧
      ((η = δ ∧ (∀ z, M.mem z U ↔ GhUnionSmallIn Z R T z) ∧ ¬ GhInternalMarkedWitness Z old x f g) ∨
        (η = γ ∧ (∀ z, La_d T z ↔ La_d V z) ∧
          (GhInternalMarkedWitness Z old x f g ↔ γ = α))) ∧
      (GhInternalMarkedWitness Z old x f g ↔ M.mem δ η ∧ γ = α) := by
  obtain ⟨G,T,old,scs,A,S,point,α,η,ha,ht,_,_,iff',_⟩ := gh_indexed_old_theta_cut Z gap
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,_,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  obtain ⟨D,dr,miss,cut⟩ := gh_first_omission Z gap.real gap.ad gap.dc gap.theta gap.finite
    gap.minimum cr np
  obtain ⟨V,v⟩ := seed_exists Z D R
  obtain ⟨b,bound⟩ := theta_exists (la_model_zf_l V Z v.transitive) (v.real Z)
  let γ := b.val
  have hv : ThetaAt Z v γ := ⟨b,rfl,bound⟩
  obtain ⟨dg,de,eg,alt⟩ := gh_union_old_cut Z un height card dr v hv cut scs old ht gap
  have ga := gh_omission_theta_bound Z gap point ha dr v hv cut
  have da := ga δ dg
  have jump {B X} (t : Seed (M:=M) B R X) {ξ} (h : ThetaAt Z t ξ) :=
    gh_union_theta_jump Z gap.real gap.idx gap.ad gap.dc gap.theta un height card t h dr v hv cut gap.finite
  refine ⟨G,T,old,scs,A,S,point,D,V,v,dr,miss,cut,α,η,γ,ha,ht,hv,dg,de,eg,ga,
    fun _ _ t _ h => jump t h,?_,?_⟩
  · rcases alt with ⟨eq,_,small⟩|⟨eq,same⟩
    · refine .inl ⟨eq,small,?_⟩
      intro success
      have ae := iff'.mp success
      exact KP.mem_irrefl_d K δ ((ae.trans eq) ▸ da)
    refine .inr ⟨eq,same,iff'.trans ?_⟩
    exact ⟨fun ae => (ae.trans eq).symm,fun ga' => ga'.symm.trans eq.symm⟩
  constructor
  · intro success
    have ae := iff'.mp success
    exact ⟨ae ▸ da,Z.1.eq_of_same_members γ α fun z =>
      ⟨ga z,fun za => eg z (ae ▸ za)⟩⟩
  rintro ⟨lt,eq⟩
  have ge := (jump old ht).mp lt
  exact iff'.mpr (eq.symm.trans (Z.1.eq_of_same_members γ η (fun z => ⟨ge z,eg z⟩)))

#print axioms gh_union_indexed_interval
end UltimateL.Intro.RankMarker
