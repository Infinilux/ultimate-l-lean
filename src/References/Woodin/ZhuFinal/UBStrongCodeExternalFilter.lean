import UBStrongCodeExternalValue
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1500000

include Z W in
theorem vp_external_dense_generic {C L z F : N.Domain} {H : M.Domain}
    (order : Cond_order_d N C L z)
    (family : ∀ D,N.mem D F ↔ Dense_set_d N C L z D)
    (filter : VpFilter (e.map C) (e.map L) (e.map z) H)
    (hits : ∀ D,M.mem D (e.map F) → ∃ q,M.mem q H ∧ M.mem q D) :
    Generic_d N C L z (fun p=>M.mem (e.map p) H) := by
  obtain ⟨sub,nz,non,up,directed⟩ := filter
  have entry p q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 p q L
  have lift p (pc : M.mem p (e.map C)) : ∃ p' : N.Domain,e.map p'=p :=
    ((e.full C p).mp pc).imp fun r hr=>hr.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p pH
    exact ⟨e.mem.mp (sub (e.map p) pH),fun eq=>nz (eq ▸ pH)⟩
  · obtain ⟨p,pH⟩ := non
    obtain ⟨p',rfl⟩ := lift p (sub p pH)
    exact ⟨p',pH⟩
  · intro p q pH qC pq
    exact up (e.map p) pH (e.map q) (e.mem.mpr qC) ((entry p q).mp pq)
  · intro p q pH qH
    obtain ⟨r,rH,rp,rq⟩ := directed (e.map p) pH (e.map q) qH
    obtain ⟨r',rfl⟩ := lift r (sub r rH)
    exact ⟨r',rH,(entry r' p).mpr rp,(entry r' q).mpr rq⟩
  · intro p pH D den
    obtain ⟨E,global,read⟩ := dense_globalize_l W order (e.mem.mp (sub (e.map p) pH)) den
    obtain ⟨q,qH,qE⟩ := hits (e.map E) (e.mem.mpr ((family E).mpr global))
    obtain ⟨q',rfl⟩ := lift q (sub q qH)
    rcases ((read q').mp (e.mem.mp qE)).2.2 with no|yes
    · obtain ⟨r,rH,rq,rp⟩ := directed (e.map q') qH (e.map p) pH
      obtain ⟨r',rfl⟩ := lift r (sub r rH)
      exact (no ⟨r',⟨e.mem.mp (sub (e.map r') rH),fun eq=>nz (eq ▸ rH),(entry r' q').mpr rq⟩,
        (entry r' p).mpr rp⟩).elim
    · exact ⟨q',qH,yes.2⟩

#print axioms vp_external_dense_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
