import UBVopenkaCodeConverse
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

set_predicate VpFilter / vpFilter_m (C L z H) in M using Z.1 :=
  ⟪H ⊆ C ∧ ¬ z ∈ H ∧ (∃ p,p ∈ H) ∧
    (∀ p ∈ H,∀ q ∈ C,rd_entry0_sat_l(p,q,L) → q ∈ H) ∧
    (∀ p ∈ H,∀ q ∈ H,∃ r ∈ H,rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L))⟫

theorem vp_family_generic {C L z : (N).Domain} {H : M.Domain}
    (order : Cond_order_d N C L z) (F : (N).Domain)
    (family : ∀ D,(N).mem D F ↔ Dense_set_d N C L z D) :
    Generic_d N C L z (fun p => M.mem p.val H) ∧ M.MemberSubset H C.val ↔
      VpFilter C.val L.val z.val H ∧
      ∀ D,M.mem D F.val → ∃ q,M.mem q H ∧ M.mem q D := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have entry p q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 p q L
  have lift p (pc : M.mem p C.val) : ∃ p' : (N).Domain,p'.val=p :=
    ((e.full C p).mp pc).imp fun r hr => hr.2
  constructor
  · rintro ⟨g,sub⟩
    refine ⟨⟨sub,?_,?_,?_,?_⟩,?_⟩
    · exact fun hz => (g.proper z hz).2 rfl
    · obtain ⟨p,pH⟩ := g.inhabited
      exact ⟨p.val,pH⟩
    · intro p pH q qC pq
      obtain ⟨p',rfl⟩ := lift p (sub p pH)
      obtain ⟨q',rfl⟩ := lift q qC
      exact g.upward p' q' pH qC ((entry p' q').mpr pq)
    · intro p pH q qH
      obtain ⟨p',rfl⟩ := lift p (sub p pH)
      obtain ⟨q',rfl⟩ := lift q (sub q qH)
      obtain ⟨r,rH,rp,rq⟩ := g.directed p' q' pH qH
      exact ⟨r.val,rH,(entry r p').mp rp,(entry r q').mp rq⟩
    · intro D DF
      obtain ⟨D',D'F,rfl⟩ := (e.full F D).mp DF
      obtain ⟨p,pH⟩ := g.inhabited
      obtain ⟨q,qH,qD⟩ := g.meets p pH D' (fun r hr => ((family D').mp D'F).2 r hr.1 hr.2.1)
      exact ⟨q.val,qH,qD⟩
  · rintro ⟨⟨sub,nz,non,up,directed⟩,hits⟩
    refine ⟨⟨?_,?_,?_,?_,?_⟩,sub⟩
    · intro p pH
      exact ⟨sub p.val pH,fun eq => nz (eq ▸ pH)⟩
    · obtain ⟨p,pH⟩ := non
      obtain ⟨p',rfl⟩ := lift p (sub p pH)
      exact ⟨p',pH⟩
    · intro p q pH qC pq
      exact up p.val pH q.val qC ((entry p q).mp pq)
    · intro p q pH qH
      obtain ⟨r,rH,rp,rq⟩ := directed p.val pH q.val qH
      obtain ⟨r',rfl⟩ := lift r (sub r rH)
      exact ⟨r',rH,(entry r' p).mpr rp,(entry r' q).mpr rq⟩
    · intro p pH D den
      obtain ⟨E,global,read⟩ := dense_globalize_l W order (sub p.val pH) den
      obtain ⟨q,qH,qE⟩ := hits E.val ((family E).mpr global)
      obtain ⟨q',rfl⟩ := lift q (sub q qH)
      rcases ((read q').mp qE).2.2 with no | yes
      · obtain ⟨r,rH,rq,rp⟩ := directed q'.val qH p.val pH
        obtain ⟨r',rfl⟩ := lift r (sub r rH)
        exact (no ⟨r',⟨sub r'.val rH,fun eq => nz (eq ▸ rH),(entry r' q').mpr rq⟩,
          (entry r' p).mpr rp⟩).elim
      · exact ⟨q',qH,yes.2⟩

theorem vp_dense_family_exists {C L z : (N).Domain} :
    ∃ F : (N).Domain,∀ D,(N).mem D F ↔ Dense_set_d N C L z D :=
  dense_family_l W C L z

#print axioms vp_family_generic
#print axioms vp_dense_family_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
