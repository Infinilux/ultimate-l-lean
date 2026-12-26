import UBScaleCollapseFilter
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω X N B F j c R d S : M.Domain}
    (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (dst : Smem_d I d B S) (tb : M.TransitiveSet B)
    (iso : Mc_iso_d N B F)
    (back : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F)
    (emb : Smap_d I ω d c B X j) (sub : M.MemberSubset N X)
variable {Q T Q' T' D H : M.Domain}
    (qF : Rd_entry_d Q Q' F) (tF : Rd_entry_d T T' F)
    (gset : Gset_d Q T Q D H)
    (inhull : ∃ p, M.mem p N ∧ M.mem p H)
    (directed : ∀ p q, M.mem p N → M.mem q N → M.mem p H → M.mem q H →
      ∃ r, M.mem r N ∧ M.mem r H ∧ Entry_d M r p T ∧ Entry_d M r q T)
    (hits : ∀ D, M.mem D N → Dense_set_d M Q T Q D → ∃ p, M.mem p N ∧ M.mem p H ∧ M.mem p D)
include Z hw src tr dst tb iso back emb sub qF tF gset inhull directed hits

/-- Actual collapse of the restricted branch filter, including global
density. Genericity in the full ambient P is NOT presumed. -/
theorem collapse_global_filter_l :
    ∃ H', GlobalShellFilter Q' T' B H' ∧
      ∀ p p', Rd_entry_d p p' F → (M.mem p H ↔ M.mem p' H') := by
  let ρ : Env M 3 := ⟨fun i => [N,H,F].get i,fun _=>N⟩
  let φ : UnarySchema 3 := {code := closedₛ
    (Formula.existsMem (.bound 1) (.conj (.mem .newest (.bound 3))
      (rd_entry0_m .newest (.bound 1) (.bound 4))))}
  -- In this formula the new outer coordinate is p', and the bound
  -- existential coordinate is p. N and H are distinct fixed parameters.
  have read p' : φ.denote ρ p' ↔ ∃ p, M.mem p N ∧ M.mem p H ∧ Rd_entry_d p p' F := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨H',sep⟩ := ZF.separation_exists_d Z φ ρ B
  have members p' : M.mem p' H' ↔ M.mem p' B ∧ ∃ p, M.mem p N ∧ M.mem p H ∧ Rd_entry_d p p' F :=
    (sep p').trans (and_congr_right fun _=>read p')
  have hmem {p p'} (pp : Rd_entry_d p p' F) : M.mem p H ↔ M.mem p' H' := by
    constructor
    · intro h
      exact (members p').mpr ⟨(iso.function.bound_l pp).2,p,(iso.function.bound_l pp).1,h,pp⟩
    · intro h
      obtain ⟨_,q,qN,qH,qp⟩ := (members p').mp h
      exact (iso.injective q p p' qp pp) ▸ qH
  have get p' (hp : M.mem p' B) := iso.onto p' hp
  have fromH p' (hp : M.mem p' H') := (members p').mp hp
  have edge {p q p' q'} (pp : Rd_entry_d p p' F) (qq : Rd_entry_d q q' F) :=
    collapse_entry_iff Z hw src tr dst tb iso back emb sub pp qq tF
  refine ⟨H',⟨?_,?_,?_,?_,?_⟩,fun p p' pp=>hmem pp⟩
  · intro p' hp
    obtain ⟨_,p,_,pH,pp⟩ := fromH p' hp
    exact ⟨(iso.member p Q p' Q' pp qF).mp (gset.proper p pH).1,
      fun eq => (gset.proper p pH).2 (iso.injective p Q Q' (eq ▸ pp) qF)⟩
  · obtain ⟨p,pN,pH⟩ := inhull
    obtain ⟨p',_,pp⟩ := iso.function.2.1 p pN
    exact ⟨p',(hmem pp).mp pH⟩
  · intro p' q' pH' qQ' pq
    obtain ⟨_,p,_,pH,pp⟩ := fromH p' pH'
    obtain ⟨q,qq⟩ := get q' (tb Q' (iso.function.bound_l qF).2 q' qQ')
    exact (hmem qq).mp (gset.upward p q pH ((iso.member q Q q' Q' qq qF).mpr qQ') ((edge pp qq).mp pq))
  · intro p' q' pH' qH'
    obtain ⟨_,p,pN,pH,pp⟩ := fromH p' pH'
    obtain ⟨_,q,qN,qH,qq⟩ := fromH q' qH'
    obtain ⟨r,rN,rH,rp,rq⟩ := directed p q pN qN pH qH
    obtain ⟨r',_,rr⟩ := iso.function.2.1 r rN
    exact ⟨r',(hmem rr).mp rH,(edge rr pp).mpr rp,(edge rr qq).mpr rq⟩
  · intro D' DB dense
    obtain ⟨D,dd⟩ := get D' DB
    obtain ⟨p,pN,pH,pD⟩ := hits D (iso.function.bound_l dd).1
      ((collapse_dense_iff Z hw src tr dst tb iso back emb sub qF tF dd).mp dense)
    obtain ⟨p',_,pp⟩ := iso.function.2.1 p pN
    exact ⟨p',(hmem pp).mp pH,(iso.member p D p' D' pp dd).mp pD⟩

#print axioms collapse_global_filter_l
end UltimateL.HODSeat.UBScaleSource
