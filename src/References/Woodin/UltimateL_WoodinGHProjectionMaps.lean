import UltimateL_WoodinGHProjectionRow

/-! Auxiliary graphs and joins for a witness tree with no definability
assumption. Only the resulting operator needs to be OD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {D L E s f X : M.Domain} (hw : M.IsOmega ω)
  (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
  (ord : M.IsOrdinal B) (bk : M.mem B κ)

include hw index in
theorem gh_plain_sources {T : M.Domain} :
    ∃ B L, Fn0_d I B L ∧
      ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q T κ s X := by
  let φ : BinarySchema 5 := ⟨closedₛ ghSourceOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,T,κ].get i,fun _ => ω⟩
  have sat s X : φ.denote ρ s X ↔ GhSourceOf ω P Q T κ s X := by
    simp only [φ,schema_read,ghSourceOf_sat_l Z.1]
    rfl
  refine gh_plain_table Z φ ρ _ sat ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s ((hw.isOrdinal K).transitive n nw)
    exact ⟨X,n,nw,fn0_of_function_l K sf,A,R,h⟩
  · rintro s _ X Y ⟨n,_,sf,A,R,h⟩ ⟨m,_,sm,B,S,k⟩
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
    exact (gh_stage_unique Z h k).2.2

include wk pair inj schedule index tab alpha hw in
set_option maxHeartbeats 550000 in
theorem gh_plain_batch_maps :
    ∃ Y E, Fn0_d I Y E ∧
      ∀ s f, Rd_entry_d s f E ↔ M.mem s I ∧ GhBatchMap Z ω P Q e N B D U κ F p s f := by
  let φ : BinarySchema 11 := ⟨closedₛ ghBatchMap_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 1) .newest⟩
  let ρ : Env M 11 := ⟨fun i => [ω,P,Q,e,N,B,D,U,κ,F,p].get i,fun _ => ω⟩
  have sat s f : φ.denote ρ s f ↔ GhBatchMap Z ω P Q e N B D U κ F p s f := by
    simp only [φ,schema_read,ghBatchMap_sat_l Z]
    rfl
  refine gh_plain_table Z φ ρ _ sat ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have sub := (hw.isOrdinal K).transitive.memberSubset nw
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw B D U κ s sub
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J n p
    obtain ⟨f,_,enc⟩ := gh_batch Z wk pair inj schedule index tab alpha sub h.2.2 ((rq_words_l Z).mpr ys)
    exact ⟨f,n,nw,fn0_of_function_l K sf,A,R,X,h,enc⟩
  · rintro s _ f g m ⟨_,_,sf,_,_,_,h,enc⟩
    exact gh_batch_eq Z h sf m enc

include Z in
theorem gh_plain_join {T J₀ G : M.Domain} :
    ∃ V, Tree_d G V ∧ GhJoinTree Z ω P Q T J₀ B e D G V := by
  obtainₛ V,h := ⟪b ∈ G | GhJoinNode(ω,P,Q,T,J₀,B,e,D,b)⟫
  refine ⟨V,⟨fun b vb => ((h b).mp vb).1,?_⟩,h⟩
  intro b vb r rg rb
  exact (h r).mpr ⟨rg,fun u ur => ((h b).mp vb).2 u (fun d hd => rb d (ur d hd))⟩

include Z in
theorem gh_supported_at {H : M.Domain} (space : Fseq_space_d J ω Q H)
    (sup : GhSupported Z ω P F) (qp : M.IsCartesianProduct J Q ω P) :
    ∃ T, Tree_d H T ∧ GhFiniteSupport (M := M) ω P Q T F ∧
      StrongPrefixHomogeneity Z ω P Q H T F ∧
      ∀ x, Fn0_d ω ω x → (Tp_projection_d J ω ω Q H T x ↔ GhAccept (M := M) ω P F x) := by
  obtain ⟨Q',H',T,pair',space',h⟩ := sup
  obtain rfl := Z.1.eq_of_same_members Q Q' fun q => (qp q).trans (pair' q).symm
  obtain rfl := Z.1.eq_of_same_members H H' fun b => (space b).trans (space' b).symm
  exact ⟨T,h⟩

#print axioms gh_plain_sources
#print axioms gh_plain_batch_maps
#print axioms gh_plain_join
#print axioms gh_supported_at
end UltimateL.Intro.RankMarker
