import UBVopenkaLocalFactor
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

theorem vp_local_code {w R S A d T x : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (xr : M.mem x R)
    (degree : RelDegree R S x d) (seed : Seed (M:=M) S d T)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (ss : ∀ α,M.mem α S → M.IsOrdinal α) (non : ∃ y,M.mem y A ∧ M.mem y d) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z seed.transitive
    ∀ (κ v₀ : N.Domain),N.IsOmega v₀ → N.mem v₀ κ →
      N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP W)) κ →
      ∃ (s v B a b l z E U : N.Domain),s.val=S ∧ v.val=w ∧
        (∀ y,M.mem y B.val ↔ M.mem y A ∧ M.mem y d) ∧
        VpCanonicalCode W s B v a b l z E U ∧ N.mem a κ ∧ N.mem b κ ∧
        (∀ y,N.mem y B ↔ VpIndexOutput a b l z E U y) := by
  intro N W κ v₀ v₀w v₀κ strong
  obtain ⟨s,v,r,B,es,ev,er,br,bs,trace,bp⟩ := vp_local_payoff Z real sub xr degree seed φ closed pay
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  have sOrd α (ha : N.mem α s) : N.IsOrdinal α :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (ss α.val (es ▸ ha))
  obtain ⟨y,ya,yd⟩ := non
  have yB := (trace y).mpr ⟨ya,yd⟩
  obtain ⟨y',y'B,_⟩ := (e.full B y).mp yB
  have same := br.1.eq_l W.1 v₀w
  obtain ⟨a,b,l,z,E,U,c,ak,bk,out⟩ := vp_canonical_code_of_payoff W s br bs
    ⟨y',y'B⟩ sOrd φ closed bp strong (same.symm ▸ v₀κ)
  exact ⟨s,v,B,a,b,l,z,E,U,es,ev,trace,c,ak,bk,out⟩

#print axioms vp_local_code
end UltimateL.HODSeat.RelativeDegree.Vopenka
