import UltimateL_WoodinGHCodedPowerset
import UltimateL_WoodinGHCodedMeasureTower

/-! The real decoding chart in the GH 9.2 argument is formed in the
coded admissible model itself. Only the bounded coding assertion
about the universal relation and norm is used from Moschovakis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
open UltimateL.Sealing
universe u v
variable {K : Structure.{u}} {M : Structure.{v}}
variable (k : K.Models KP) (Z : M.Models ZF) (e : FullMap K M)

include k Z in
/-- Project the single coded universal relation along the actual coded
norm graph. This construction is available in KP, and its image in
the ambient structure has the same formula with *ambient* real
quantifiers bounded by the image of the coded full real set. -/
theorem gh_decoder_chart_from_coded_norm {R η U f : K.Domain} :
    ∃ G : K.Domain, ∀ r i : M.Domain, M.mem r (e.map R) → M.mem i (e.map η) →
      (Rd_entry_d r i (e.map G) ↔ ∃ y, M.mem y (e.map R) ∧
        Rd_entry_d r y (e.map U) ∧ Rd_entry_d y i (e.map f)) := by
  obtain ⟨P,p⟩ := KP.kprod_exists_l k R η
  obtainₛ G, g := ⟪q ∈ P | ∃ r ∈ R, ∃ i ∈ η,
    kpair0_sat_l(q,r,i) ∧ ∃ y ∈ R, rd_entry0_sat_l(r,y,U) ∧ rd_entry0_sat_l(y,i,f)⟫ via₀ k
  have law (r i : K.Domain) (rR : K.mem r R) (iη : K.mem i η) :
      Rd_entry_d r i G ↔ ∃ y, K.mem y R ∧ Rd_entry_d r y U ∧ Rd_entry_d y i f := by
    constructor
    · rintro ⟨q,pq,qG⟩
      obtain ⟨_,r',_,i',_,pq',y,yr,uy,fy⟩ := (g q).mp qG
      obtain ⟨rEq,iEq⟩ := kpair_injective_l K pq pq'
      rw [rEq,iEq]
      exact ⟨y,yr,uy,fy⟩
    · rintro ⟨y,yr,uy,fy⟩
      obtain ⟨q,pq⟩ := (kp_pair_l k).total r i
      exact ⟨q,pq,(g q).mpr
        ⟨(p q).mpr ⟨r,rR,i,iη,pq⟩,r,rR,i,iη,pq,y,yr,uy,fy⟩⟩
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  refine ⟨G,?_⟩
  intro r i hr hi
  obtain ⟨r',rR,rfl⟩ := (e.full R r).mp hr
  obtain ⟨i',iη,rfl⟩ := (e.full η i).mp hi
  constructor
  · intro h
    obtain ⟨y,yr,uy,fy⟩ := (law r' i' rR iη).mp ((edge r' i' G).mpr h)
    exact ⟨e.map y,e.mem.mpr yr,(edge r' y U).mp uy,(edge y i' f).mp fy⟩
  · rintro ⟨y,yr,uy,fy⟩
    obtain ⟨y',yr',rfl⟩ := (e.full R y).mp yr
    exact (edge r' i' G).mp ((law r' i' rR iη).mpr
      ⟨y',yr',(edge r' y' U).mpr uy,(edge y' i' f).mpr fy⟩)

include Z in
/-- The bounded ambient coding assertion for the universal relation
under the given norm suffices to reconstruct every relevant actual
powerset: neither the projected chart nor a powerset of the carrier
is supplied separately. -/
theorem gh_actual_coded_carrier_powerset_of_norm {D η h R U f : K.Domain}
    (hF : K.IsSetInjectionFromTo (kp_pair_l k) h D η)
    (codes : ∀ S, M.MemberSubset S (e.map η) →
      ∃ r, M.mem r (e.map R) ∧ ∀ i, M.mem i (e.map η) →
        (M.mem i S ↔ ∃ y, M.mem y (e.map R) ∧
          Rd_entry_d r y (e.map U) ∧ Rd_entry_d y i (e.map f))) :
    ∃ P : K.Domain, K.IsPowerSetOf P D ∧ M.IsPowerSetOf (e.map P) (e.map D) := by
  obtain ⟨G,g⟩ := gh_decoder_chart_from_coded_norm k Z e (R := R) (η := η) (U := U) (f := f)
  exact gh_actual_coded_carrier_powerset k Z e hF fun S small => by
    obtain ⟨r,rR,row⟩ := codes S small
    exact ⟨r,rR,fun i iη => (row i iη).trans (g r i rR iη).symm⟩

include Z in
/-- In the GH coded model the whole strong branch condition is
genuine, without assuming any carrier powerset or separately captured
test sequence. One bounded coding relation is used for both the
common carrier and the index-by-carrier incidence matrix. -/
theorem gh_ambient_joint_completeness_of_coded_norm
    {w p N L B η hL hB R U f : K.Domain}
    (hLF : K.IsSetInjectionFromTo (kp_pair_l k) hL L η)
    (hBF : K.IsSetInjectionFromTo (kp_pair_l k) hB B η)
    (prod : K.IsCartesianProduct (kp_pair_l k) B w L)
    (bounds : ∀ n W A, Rd_entry_d n W N → K.mem A W → K.MemberSubset A L)
    (codes : ∀ S, M.MemberSubset S (e.map η) →
      ∃ r, M.mem r (e.map R) ∧ ∀ i, M.mem i (e.map η) →
        (M.mem i S ↔ ∃ y, M.mem y (e.map R) ∧
          Rd_entry_d r y (e.map U) ∧ Rd_entry_d y i (e.map f)))
    (complete : Rq_thread_complete_d w p N) :
    Rq_thread_complete_d (e.map w) (e.map p) (e.map N) := by
  obtain ⟨P,hP,_⟩ := gh_actual_coded_carrier_powerset_of_norm k Z e hLF codes
  obtain ⟨Q,_,hQ⟩ := gh_actual_coded_carrier_powerset_of_norm k Z e hBF codes
  exact gh_ambient_joint_completeness_of_coded_incidence k Z e hP prod bounds
    (fun S hS => ((e.full Q S).mp ((hQ S).mpr hS)).imp (fun a h => h.2)) complete

#print axioms gh_decoder_chart_from_coded_norm
#print axioms gh_actual_coded_carrier_powerset_of_norm
#print axioms gh_ambient_joint_completeness_of_coded_norm
end UltimateL.Intro.RankMarker
