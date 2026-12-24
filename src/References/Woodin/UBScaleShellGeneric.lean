import UBScaleRelShellTransfer

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {N E : Structure.{u}} (WN : N.Models ZF) (WE : E.Models ZF)
variable (π : CheckedMap N E)
variable {Q T z B H : N.Domain}
include WN WE

/-- Transport a genuine filter meeting only a specified shell's dense
sets. This is NOT the stronger assertion that it is generic over N. -/
theorem partial_gset_image (h : Gset_d Q T z B H) :
    Gset_d (π.map Q) (π.map T) (π.map z) (π.map B) (π.map H) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p ph
    obtain ⟨q,qh,rfl⟩ := (π.full H p).mp ph
    have g := h.proper q qh
    exact ⟨(π.full Q _).mpr ⟨q,g.1,rfl⟩,fun eq => g.2 (π.inj eq)⟩
  · obtain ⟨q,qh⟩ := h.inhabited
    exact ⟨π.map q,(π.full H _).mpr ⟨q,qh,rfl⟩⟩
  · intro p q ph qq pq
    obtain ⟨a,ah,rfl⟩ := (π.full H p).mp ph
    obtain ⟨b,bq,rfl⟩ := (π.full Q q).mp qq
    have ab := (checked_rd_iff WN WE π a b T).mpr pq
    exact (π.full H _).mpr ⟨b,h.upward a b ah bq ab,rfl⟩
  · intro p q ph qh
    obtain ⟨a,ah,rfl⟩ := (π.full H p).mp ph
    obtain ⟨b,bh,rfl⟩ := (π.full H q).mp qh
    obtain ⟨r,rh,ra,rb⟩ := h.directed a b ah bh
    exact ⟨π.map r,(π.full H _).mpr ⟨r,rh,rfl⟩,
      (checked_rd_iff WN WE π r a T).mp ra,(checked_rd_iff WN WE π r b T).mp rb⟩
  · intro p ph D DB dense
    obtain ⟨a,ah,rfl⟩ := (π.full H p).mp ph
    obtain ⟨d,db,rfl⟩ := (π.full B D).mp DB
    have d' := (image_dense_set_l WN WE.1 π.map π.inj π.full).mp dense
    obtain ⟨r,rh,rd⟩ := h.meets a ah d db d'
    exact ⟨π.map r,(π.full H _).mpr ⟨r,rh,rfl⟩,(π.full d _).mpr ⟨r,rd,rfl⟩⟩

variable {M : Structure.{u}} (Z : M.Models ZF)
    (e : CheckedMap M E)
    {Q₀ T₀ P D : M.Domain}
include Z

/-- If the old transitive shell includes all dense subsets of the small
ground poset, a filter certified by its copied shell in the tower is
a real V-generic filter in the SAME ambient forcing extension. -/
theorem shell_generic_ground
    (O : Cond_order_d M Q₀ T₀ Q₀) (trans : M.TransitiveSet P)
    (power : M.IsPowerSetOf D Q₀) (dp : M.mem D P)
    (qc : π.map Q=e.map Q₀) (tc : π.map T=e.map T₀) (zc : π.map z=e.map Q₀)
    (bc : π.map B=e.map P)
    (h : Gset_d Q T z B H) :
    Generic_d M Q₀ T₀ Q₀ (fun p => E.mem (e.map p) (π.map H)) ∧
      E.MemberSubset (π.map H) (e.map Q₀) := by
  have cover U (dense : Dense_set_d M Q₀ T₀ Q₀ U) : M.mem U P :=
    trans D dp U ((power U).mpr (fun p pu => (dense.1 p pu).1))
  have image := partial_gset_image WN WE π h
  rw [qc,tc,zc,bc] at image
  exact ⟨Gset_d.ground_global_l Z WE.1 e.map e.inj e.full O cover image,
    fun p ph => (image.proper p ph).1⟩

#print axioms partial_gset_image
#print axioms shell_generic_ground
end UltimateL.HODSeat.UBScaleSource

