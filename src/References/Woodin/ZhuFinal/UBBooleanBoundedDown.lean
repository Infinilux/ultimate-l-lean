import UBBooleanRankCode
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem bounded_subset_down (e : FullMap N M) {μ X F : N.Domain} {A : M.Domain}
    (fi : N.IsSetInjectionFromTo J F X μ)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (sub : M.MemberSubset A (e.map X)) : ∃ a, e.map a=A := by
  have inj := KP.kp_injection_image_l (ZF.modelsKP W) K e.map e.inj e.full fi
  let m := e.map μ
  let G := e.map F
  obtainₛ C,cut := ⟪i ∈ m | ∃ p ∈ A, rd_entry0_sat_l(p,i,G)⟫
  obtain ⟨c,eq⟩ := powers C (fun i ic=>((cut i).mp ic).1)
  obtainₛ a,ar := ⟪p ∈ X | ∃ i ∈ c, rd_entry0_sat_l(p,i,F)⟫
  refine ⟨a,Z.1.eq_of_same_members _ _ fun y=>⟨?_,?_⟩⟩
  · intro ya
    obtain ⟨p,pa,rfl⟩ := (e.full a y).mp ya
    obtain ⟨px,i,ic,pi⟩ := (ar p).mp pa
    have Ipi : Rd_entry_d (e.map p) (e.map i) (e.map F) := by
      obtain ⟨z,pz,zF⟩ := pi
      exact ⟨e.map z,image_kpair_l e.map e.full pz,e.mem.mpr zF⟩
    have ici : M.mem (e.map i) C := eq ▸ e.mem.mpr ic
    obtain ⟨_,q,qa,qi⟩ := (cut _).mp ici
    exact (inj.2 q (e.map p) (e.map i) qi Ipi) ▸ qa
  · intro yA
    obtain ⟨p,px,rfl⟩ := (e.full X y).mp (sub y yA)
    obtain ⟨i,iμ,pi⟩ := fi.1.2.2 p px
    have Ipi : Rd_entry_d (e.map p) (e.map i) (e.map F) := by
      obtain ⟨z,pz,zF⟩ := pi
      exact ⟨e.map z,image_kpair_l e.map e.full pz,e.mem.mpr zF⟩
    have ici := (cut (e.map i)).mpr ⟨e.mem.mpr iμ,e.map p,yA,Ipi⟩
    exact e.mem.mpr ((ar p).mpr ⟨px,i,e.mem.mp (eq.symm ▸ ici),pi⟩)

include Z W in
theorem bounded_product_down (e : FullMap N M) {μ w X Y : N.Domain} {A : M.Domain}
    (hw : N.IsOmega w) (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (smallX : N.CardinalLessOrEqual J X μ) (smallY : N.CardinalLessOrEqual J Y μ)
    (sub : ∀ p, M.mem p A → ∃ x y, M.mem x (e.map X) ∧ M.mem y (e.map Y) ∧ KPair_d M p x y) :
    ∃ a, e.map a=A := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W J X Y
  have small : N.CardinalLessOrEqual J P μ := by
    obtain ⟨δ,oδ,hs⟩ := KP.ordinal_successor_l (ZF.modelsKP W) oμ
    have μδ := hs.predecessor_mem
    obtain ⟨κ,hκ,inf,⟨g,hg⟩,_⟩ := ZF.common_cardinal_l J W oδ
      (ordinal_down_l (ZF.modelsKP W) (hw.isOrdinal (ZF.modelsKP W)) oδ wμ μδ) μδ μδ
    obtain ⟨eX,ei⟩ := smallX
    obtain ⟨f,fi⟩ := smallY
    obtain ⟨j,ji⟩ := ZF.infinite_product_l J W hw inf
      (ZF.exists_compositionInjection W J ei hg) (ZF.exists_compositionInjection W J fi hg) prod
    have subκ : N.MemberSubset κ μ := ((hs κ).mp hκ).elim (oμ.transitive κ) (fun eq x hx => (eq x).mp hx)
    obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection W J subκ
    exact ZF.exists_compositionInjection W J ji ki
  obtain ⟨f,fi⟩ := small
  have img := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  exact bounded_subset_down Z W e fi powers (fun p pa=>by
    obtain ⟨x,y,xX,yY,xy⟩ := sub p pa
    exact (img p).mpr ⟨x,xX,y,yY,xy⟩)

#print axioms bounded_subset_down
#print axioms bounded_product_down
end UltimateL.HODSeat.UBScaleSource
