import UltimateL_WoodinGHNormWadgeNames
import UltimateL_WoodinGHNormSuccessorSeparation
import UltimateL_WoodinGHRealSeed
import UltimateL_WoodinGHClubWords

/-! A nonempty *actual set belonging to a Jensen successor*, consisting
of signed preimages of B, has a single surjection from all Baire reals
belonging to that same successor. Arbitrary strings are sent to the
distinguished default if and only if they name no member of the family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 2500000

private set_predicate SignedListPair / signedListPair_m (w R f g d B P v p) in M using Z.1 :=
  ⟪∃ k ∈ R, ∃ Y ∈ P, kpair0_sat_l(p,k,Y) ∧ (GhNormSignedName(w,R,f,g,d,B,k,Y) ∨
    (Formula.satisfies_extensionalEq_iff_eq(Y,v) ∧ ¬∃ A ∈ P, GhNormSignedName(w,R,f,g,d,B,k,A)))⟫

private theorem pair_delta {n} (w R f g d B P v p : Term n) : (signedListPair_m w R f g d B P v p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (gh_norm_signed_name_delta ..)
    (.conj (.atom ..) (.neg (.existsMem _ (gh_norm_signed_name_delta ..)))))))

theorem gh_norm_successor_wadge_listing {V U w R f g I B P : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I) (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (ru : M.mem R U) (bu : M.mem B U) (br : M.MemberSubset B R)
    (pu : M.mem P U) (ne : ∃ v, M.mem v P)
    (cone : ∀ Y, M.mem Y P → M.MemberSubset Y R ∧ GhSignedReducible Z R I Y B) :
    ∃ G, M.mem G U ∧ M.IsSetFunctionFromTo J G R P ∧ M.IsSetSurjectiveOnto J G R P := by
  obtain ⟨d,dr,names⟩ := gh_norm_signed_names Z real idx words br
  obtain ⟨v,vp⟩ := ne
  have rud := (jh_step_spec_l P₀ step).1
  have tr := jh_step_transitive_l P₀ tv step
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨X,xu,prod⟩ := gh_club_product Z rud ru pu
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ signedListPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ pair_delta .. }
  let ρ : Env M 8 := ⟨fun i=>[w,R,f,g,d,B,P,v].get i,fun _=>w⟩
  obtain ⟨G,gu,table⟩ := gh_norm_successor_separation Z tv step xu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases (tr R ru d dr) (Fin.cases bu (Fin.cases pu (Fin.cases (tr P pu v vp) (fun i=>i.elim0)))))))))
  let N := fun k A => GhNormSignedName (M:=M) w R f g d B k A
  let rule := fun k A => N k A ∨ A=v ∧ ¬∃Y, M.mem Y P ∧ N k Y
  have cut p : M.mem p G ↔ M.mem p X ∧ SignedListPair (M:=M) w R f g d B P v p := by
    rw [table];simp only [φ,schema_read,signedListPair_sat_l Z];rfl
  have edge k A : Rd_entry_d k A G ↔ M.mem k R ∧ M.mem A P ∧ rule k A := by
    constructor
    · rintro ⟨p,pc,pg⟩
      obtain ⟨_,k',kr',A',ap',pc',r⟩ := (cut p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
      exact ⟨kr',ap',r⟩
    · rintro ⟨kr,ap,r⟩
      obtain ⟨p,pc⟩ := J.total k A
      exact ⟨p,pc,(cut p).mpr ⟨(prod p).mpr ⟨k,kr,A,ap,pc⟩,k,kr,A,ap,pc,r⟩⟩
  have fn : Fn0_d R P G := by
    refine ⟨fun p pg => ?_,?_,?_⟩
    · obtain ⟨k,kr,A,ap,pc⟩ := (prod p).mp ((cut p).mp pg).1
      exact ⟨k,kr,A,ap,pc⟩
    · intro k kr
      by_cases yes : ∃ A, M.mem A P ∧ N k A
      · obtain ⟨A,ap,r⟩ := yes
        exact ⟨A,ap,(edge k A).mpr ⟨kr,ap,.inl r⟩⟩
      · exact ⟨v,vp,(edge k v).mpr ⟨kr,vp,.inr ⟨rfl,yes⟩⟩⟩
    · intro k _ A ap D dp ka kd
      rcases ((edge k A).mp ka).2.2 with read|⟨av,none⟩
      · rcases ((edge k D).mp kd).2.2 with read'|⟨_,none⟩
        · exact gh_norm_signed_name_unique Z real idx (cone A ap).1 (cone D dp).1 read read'
        · exact (none ⟨A,ap,read⟩).elim
      · rcases ((edge k D).mp kd).2.2 with read'|⟨dv,_⟩
        · exact (none ⟨D,dp,read'⟩).elim
        · exact av.trans dv.symm
  refine ⟨G,gu,fn0_function_l K fn,?_⟩
  intro A ap
  obtain ⟨k,kr,r⟩ := names A (cone A ap).1 (cone A ap).2
  exact ⟨k,kr,(edge k A).mpr ⟨kr,ap,.inl r⟩⟩

#print axioms gh_norm_successor_wadge_listing
end UltimateL.Intro.RankMarker
