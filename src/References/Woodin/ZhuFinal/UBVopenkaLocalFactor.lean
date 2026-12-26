import UBVopenkaLocalColumns
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- For each degree d the original relative payoff has exactly its
trace A intersect d in the canonical factor L(S,d). The parameter S
and every real keep their literal values; no satisfaction of the
ambient model is assumed in the inner model. -/
theorem vp_local_payoff {w R S A d T x : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (xr : M.mem x R) (degree : RelDegree R S x d) (seed : Seed (M:=M) S d T)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z seed.transitive
    ∃ (s v r a : N.Domain),s.val=S ∧ v.val=w ∧ r.val=d ∧
      Baire_d (kp_pair_l (ZF.modelsKP W)) v r ∧
      N.MemberSubset a r ∧
      (∀ y,M.mem y a.val ↔ M.mem y A ∧ M.mem y d) ∧
      (∀ y,N.mem y r → (N.mem y a ↔ Formula.satisfies
        (⟨fun i=>[s,y].get i,fun _=>s⟩ : Env N 2) (vpPay_m φ))) := by
  intro N W
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let s : N.Domain := ⟨S,seed.contains_left Z⟩
  have allOrd α (oa : M.IsOrdinal α) : ∃ b,N.IsOrdinal b ∧ e.map b=α := by
    let b : N.Domain := ⟨α,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oa⟩
    exact ⟨b,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oa,rfl⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have ev : v.val=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vw)).symm
  obtain ⟨r,br⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W)) W vw
  obtain ⟨U,u⟩ := seed_exists Z S x
  have same := relative_degree_factor Z real xr u degree seed
  have er : r.val=d := Z.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro yr
      obtain ⟨b,bb,rfl⟩ := (e.full r y).mp yr
      have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 b).mp bb)
      have fn' : M.IsSetFunctionFromTo J b.val w w := ev ▸ fn
      exact (degree b.val).mpr ⟨(real.2 b.val).mpr fn',
        (rel_le_seed Z u).mpr ((same b.val).mpr b.property)⟩
    · intro yd
      obtain ⟨yr,le⟩ := (degree y).mp yd
      let b : N.Domain := ⟨y,(same y).mp ((rel_le_seed Z u).mp le)⟩
      have fn : M.IsSetFunctionFromTo J (e.map b) (e.map v) (e.map v) := by
        change M.IsSetFunctionFromTo J y v.val v.val
        rw [ev]
        exact (real.2 y).mp yr
      exact e.mem.mpr ((br.2 b).mpr (function_down Z W e fn))
  obtain ⟨a,asub,atrace,ap⟩ := vp_local_payoff_generic Z W e allOrd (s:=s) real br
    (show e.map v=w from ev) sub φ closed pay
  refine ⟨s,v,r,a,rfl,ev,er,br,asub,?_,ap⟩
  intro y
  exact (atrace y).trans (and_congr Iff.rfl (show M.mem y r.val ↔ M.mem y d from er ▸ Iff.rfl))

#print axioms vp_local_payoff
end UltimateL.HODSeat.RelativeDegree.Vopenka
