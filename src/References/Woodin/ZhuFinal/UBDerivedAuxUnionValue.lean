import UBDerivedAuxRealDense
import UBDerivedAuxUnion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E X : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF) (ZX : X.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
local_alias "KX" => ZF.modelsKP ZX
local_alias "IX" => kp_pair_l KX
set_option maxHeartbeats 3000000

include ZW ZE ZX in
/-- The full generic is an actual set in the auxiliary extension,
not merely an external predicate. Its members are precisely the
literal upward-closure reads from the accepted original states. -/
theorem vp_aux_union_value (j : FullMap W E) (k : FullMap E X)
    {ω A P L F B : W.Domain} {Q : E.Domain} {Haux : X.Domain} {G : E.Domain→Prop}
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J F ω B)
    (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map F) p)
    (proper : ∀ p,G p→E.mem p Q)
    (read : ∀ p,X.mem p Haux↔∃ z,G z∧k.map z=p) :
    ∃ F₀,X.MemberSubset F₀ (k.map (j.map P))∧
      ∀ p,X.mem (k.map (j.map p)) F₀↔VpAuxUnion ZW j P G p := by
  let ρ : Env X 1 := ⟨fun _=>Haux,fun _=>Haux⟩
  let φ : UnarySchema 1 := {code:=closedₛ set[2] ⟪∃ z ∈ ⌜(.bound 1 : Term 2)⌝ₛ,∃ n H,
    ⌜kpair0_m⌝ₚ(z,n,H) ∧ ∃ q ∈ H,⌜fp_le_m (𝒞:=kpair_convention_l)⌝ₚ(q,⌜(.bound 0 : Term 2)⌝ₛ)⟫}
  have sat p : φ.denote ρ p↔∃ z,X.mem z Haux∧∃ n H,KPair_d X z n H∧∃ q,X.mem q H∧Fp_le_d IX q p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l ZX.1,fp_le_sat_l IX,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨F₀,fr⟩ := ZF.separation_exists_d ZX φ ρ (k.map (j.map P))
  have fr' p := (fr p).trans (and_congr_right fun _=>sat p)
  refine ⟨F₀,fun p hp=>((fr' p).mp hp).1,fun p=>?_⟩
  constructor
  · intro fp
    obtain ⟨pP,z,zH,n,H,pair,q,qH,qp⟩ := (fr' _).mp fp
    obtain ⟨z₀,gz,rfl⟩ := (read z).mp zH
    obtain ⟨n₀,H₀,C,S,hn,pt,stage,hs,gen⟩ := (vp_aux_state_read ZW ZE j prod table rows).mp ((qs z₀).mp (proper z₀ gz))
    obtain ⟨rfl,rfl⟩ := kpair_injective_l X pair (image_kpair_l k.map k.full pt)
    obtain ⟨q₀,qH₀,rfl⟩ := (k.full H₀ q).mp qH
    obtain ⟨q',qC,rfl⟩ := (j.full C q₀).mp (hs q₀ qH₀)
    exact ⟨j.mem.mp (k.mem.mp pP),z₀,n₀,H₀,q',gz,pt,qH₀,
      (vp_fp_le_image ZW ZE j).mpr ((vp_fp_le_image ZE ZX k).mpr qp)⟩
  · rintro ⟨pP,z,n,H,q,gz,pt,qh,qp⟩
    exact (fr' _).mpr ⟨k.mem.mpr (j.mem.mpr pP),k.map z,(read _).mpr ⟨z,gz,rfl⟩,k.map (j.map n),k.map H,
      image_kpair_l k.map k.full pt,k.map (j.map q),k.mem.mpr qh,(vp_fp_le_image ZE ZX k).mp ((vp_fp_le_image ZW ZE j).mp qp)⟩

#print axioms vp_aux_union_value
end UltimateL.HODSeat.RelativeDegree.Vopenka
