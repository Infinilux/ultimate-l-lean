import UltimateL_WoodinSTUniformObstruction

/-! The original trace has a greatest Suslin width, or there is
a total presented relation of a very special form with no uniformizer
whose graph is presented.  This is an alternative, not a proof of
uniformization or of the largest-width branch of reflection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


def GhSTFailedRelation (w R θ A : M.Domain) : Prop :=
  GhPresented Z w R θ A ∧
  (∀ x, M.mem x R → ∃ b t, M.mem b R ∧ M.mem t R ∧ GhSplit Z w t x b ∧ M.mem t A) ∧
  ¬ ∃ G, Fn0_d R R G ∧ GhBinaryTest Z w R θ (fun x b => Rd_entry_d x b G) ∧
    ∀ x b, Rd_entry_d x b G → ∀ t, M.mem t R → GhSplit Z w t x b → M.mem t A

theorem gh_st_failed_relation {w R θ H S F : M.Domain} (real : Baire_d J w R)
    (miss : GhSTNamedFailure Z w R θ H S F) :
    ∃ A, GhSTFailedRelation Z w R θ A ∧
      ∀ t, M.mem t R → ∀ x b, GhSplit Z w t x b →
        (M.mem t A ↔ GhSTEnumRow (M:=M) H S w F x b) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨A,pa,read⟩ := miss.1 co.1 co.2.1
  have row t (tr : M.mem t R) x b (pair : GhSplit Z w t x b) :
      M.mem t A ↔ GhSTEnumRow (M:=M) H S w F x b := by
    have tf := fn0_of_function_l K ((real.2 _).mp tr)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) pair
    exact read t tf
  refine ⟨A,⟨pa,?_,?_⟩,row⟩
  · intro x xr
    obtain ⟨b,br,hit⟩ := miss.2.1 x xr
    obtain ⟨t,tr,pair⟩ := gh_split_pair Z real xr br
    exact ⟨b,t,br,tr,pair,(row t tr x b pair).mpr hit⟩
  rintro ⟨G,fn,test,good⟩
  refine miss.2.2 ⟨G,fn,?_,@test⟩
  intro x b xb
  obtain ⟨xr,br⟩ := fn.bound_l xb
  obtain ⟨t,tr,pair⟩ := gh_split_pair Z real xr br
  exact (row t tr x b pair).mp (good x b xb t tr pair)

set_option maxHeartbeats 3500000 in
theorem gh_st_trace_uniform_alternative : GhTraced fun {N} W R => ∃ w θ δ,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R ∧ Theta (kp_pair_l (ZF.modelsKP W)) R θ ∧
    GhSTWidthSup W w R θ δ ∧ (GhSTWidth W w R δ ∨
      ∃ f g U ζ ξ S η H Y P F π A,
        Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g ∧ GhSCSUniverse W w R f g U ∧
        GhUnionHeight (M:=N) U ζ ∧ N.IsCardinal (kp_pair_l (ZF.modelsKP W)) ζ ∧
        N.MemberSubset ζ δ ∧ N.mem ξ η ∧ N.MemberSubset S ξ ∧ N.mem S U ∧ N.mem η ζ ∧
        N.IsCardinal (kp_pair_l (ZF.modelsKP W)) η ∧ N.mem w η ∧
        H_d (kp_pair_l (ZF.modelsKP W)) η H ∧ N.mem H U ∧ GhSTAtlas W w R θ H Y P F π ∧
        GhSTNamedFailure W w R θ H S F ∧ GhSTFailedRelation W w R θ A ∧
        ∀ t, N.mem t R → ∀ x b, GhSplit W w t x b →
          (N.mem t A ↔ GhSTEnumRow (M:=N) H S w F x b)) := by
  intro V C cnt pc tr v R A S outer sub ub seed D
  let W := la_model_zf_l S D seed.transitive
  obtain ⟨w,θ,δ,real,th,sup,cases⟩ := gh_st_trace_union_product V C cnt pc tr outer sub ub seed
  refine ⟨w,θ,δ,real,th,sup,?_⟩
  rcases cases with hit|failure
  · exact .inl hit
  right
  obtain ⟨ad,_,w',_,real',_,dc,_⟩ := gh_traced_local_ad_plus_checked V C cnt pc tr outer sub ub seed
  obtain rfl := real.1.eq_l W.1 real'.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W real.1
  obtain ⟨U,un⟩ := gh_parameter_universe W real idx
  obtain ⟨ζ,height,card,_,_⟩ := gh_union_height W real idx ad dc th un
  obtain ⟨_,zd,_,wide⟩ := failure f g U ζ idx un height card
  obtain ⟨ξ,T,η,H,Y,P,F,π,xe,sub',tu,ez,ce,we,hh,hu,atls,miss⟩ :=
    gh_st_uniform_obstruction W real idx ad dc th un height card wide
  obtain ⟨B,bad,eq⟩ := gh_st_failed_relation W real miss
  exact ⟨f,g,U,ζ,ξ,T,η,H,Y,P,F,π,B,idx,un,height,card,zd,
    xe,sub',tu,ez,ce,we,hh,hu,atls,miss,bad,eq⟩

#print axioms gh_st_failed_relation
#print axioms gh_st_trace_uniform_alternative
end UltimateL.Intro.RankMarker
