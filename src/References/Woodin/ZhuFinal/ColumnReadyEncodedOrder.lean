import ColumnReadyFullNormCert
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2000000

set_predicate VpEncodedDomain / vp_encoded_domain_m (w R f g V p a F D i) in M satisfies vp_encoded_domain_read :=
  ⟪∃z∈D,kpair0_sat_l(z,i,i)∧VpReadyFiberBit(w,R,f,g,V,p,a,F,z)⟫
theorem vp_encoded_domain_delta {n} (w R f g V p a F D i : Term n) :
    (vp_encoded_domain_m w R f g V p a F D i).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (vp_ready_fiber_bit_delta ..))

set_predicate VpEncodedOrder / vp_encoded_order_m (w R f g V p a F κ z) in M satisfies vp_encoded_order_read :=
  ⟪VpReadyFiberBit(w,R,f,g,V,p,a,F,z)∧∃i∈κ,∃j∈κ,¬GhEqual(i,j)∧kpair0_sat_l(z,i,j)⟫
theorem vp_encoded_order_delta {n} (w R f g V p a F κ z : Term n) :
    (vp_encoded_order_m w R f g V p a F κ z).IsDelta0 :=
  .conj (vp_ready_fiber_bit_delta ..) (.existsMem _ (.existsMem _ (.conj (.neg (.atom ..)) (kpair0_delta_l ..))))

set_predicate VpEncodedOrderRead / vp_encoded_order_read_m (w R f g V p a F κ D C W) in M :=
  ⟪C⊆κ∧W⊆D∧
    (∀i∈κ,(i∈C↔VpEncodedDomain(w,R,f,g,V,p,a,F,D,i)))∧
    (∀z∈D,(z∈W↔VpEncodedOrder(w,R,f,g,V,p,a,F,κ,z)))⟫
theorem vp_encoded_order_read_delta {n} (w R f g V p a F κ D C W : Term n) :
    (vp_encoded_order_read_m w R f g V p a F κ D C W).IsDelta0 :=
  .conj (.atom ..) (.conj (.atom ..) (.conj
    (.forallMem _ (.iff (.mem ..) (vp_encoded_domain_delta ..)))
    (.forallMem _ (.iff (.mem ..) (vp_encoded_order_delta ..)))))

include Z in
theorem vp_encoded_order_unique {w R f g V p a F κ D C W C' W' : M.Domain}
    (u : VpEncodedOrderRead w R f g V p a F κ D C W)
    (v : VpEncodedOrderRead w R f g V p a F κ D C' W') : C=C'∧W=W' := by
  refine ⟨Z.1.eq_of_same_members _ _ fun i=>?_,Z.1.eq_of_same_members _ _ fun z=>?_⟩
  · by_cases h : M.mem i κ
    · exact (u.2.2.1 i h).trans (v.2.2.1 i h).symm
    · exact iff_of_false (fun hi=>h (u.1 i hi)) (fun hi=>h (v.1 i hi))
  · by_cases h : M.mem z D
    · exact (u.2.2.2 z h).trans (v.2.2.2 z h).symm
    · exact iff_of_false (fun hz=>h (u.2.1 z hz)) (fun hz=>h (v.2.1 z hz))

include Z in
/-- One fixed rud closed limit subcarrier containing all coded
ordinal-subset domains and their order relations, uniformly in
each real code p, without actual AC collection. -/
theorem vp_encoded_order_at_limit {w R f g V a F κ D B T ξ p : M.Domain}
    (trB : M.TransitiveSet B) (lim : M.IsLimitOrdinal ξ) (lev : Ja_d B ξ T)
    (rT : M.mem R T) (wT : M.mem w T) (fT : M.mem f T) (gT : M.mem g T)
    (vT : M.mem V T) (aT : M.mem a T) (ft : M.mem F T)
    (kT : M.mem κ T) (dT : M.mem D T) (pR : M.mem p R) :
    ∃C W,M.mem C T∧M.mem W T∧VpEncodedOrderRead w R f g V p a F κ D C W := by
  have tr := ja_transitive_l B K₁ trB lev.2
  have pt := tr R rT p pR
  let φ : Delta0UnarySchema 9 := {
    code := closedₛ vp_encoded_domain_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest
    delta0 := deltaₛ vp_encoded_domain_delta .. }
  let ρ : Env M 9 := ⟨fun i=>[w,R,f,g,V,p,a,F,D].get i,fun _=>w⟩
  obtain ⟨C,cT,cr⟩ := plain_jensen_limit_separation Z lim trB lev kT φ ρ
    (Fin.cases wT (Fin.cases rT (Fin.cases fT (Fin.cases gT (Fin.cases vT
      (Fin.cases pt (Fin.cases aT (Fin.cases ft (Fin.cases dT (fun i=>i.elim0))))))))))
  let ψ : Delta0UnarySchema 9 := {
    code := closedₛ vp_encoded_order_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest
    delta0 := deltaₛ vp_encoded_order_delta .. }
  let σ : Env M 9 := ⟨fun i=>[w,R,f,g,V,p,a,F,κ].get i,fun _=>w⟩
  obtain ⟨W,wt,wr⟩ := plain_jensen_limit_separation Z lim trB lev dT ψ σ
    (Fin.cases wT (Fin.cases rT (Fin.cases fT (Fin.cases gT (Fin.cases vT
      (Fin.cases pt (Fin.cases aT (Fin.cases ft (Fin.cases kT (fun i=>i.elim0))))))))))
  have Cread i : M.mem i C↔M.mem i κ∧VpEncodedDomain w R f g V p a F D i := by
    rw [cr];simp only [schema_read,φ];rw [vp_encoded_domain_read Z.1];rfl
  have Wread z : M.mem z W↔M.mem z D∧VpEncodedOrder w R f g V p a F κ z := by
    rw [wr];simp only [schema_read,ψ];rw [vp_encoded_order_read Z.1];rfl
  exact ⟨C,W,cT,wt,fun i ic=>((Cread i).mp ic).1,fun z zw=>((Wread z).mp zw).1,
    fun i ik=>(Cread i).trans (and_iff_right ik),fun z zd=>(Wread z).trans (and_iff_right zd)⟩

#print axioms vp_encoded_order_unique
#print axioms vp_encoded_order_at_limit
end UltimateL.RouteCol

