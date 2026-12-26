import ColumnFirstOmegaAD
import UBRelativeSecondBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

def RelativeStrongLimitColumn (S P x : M.Domain) : Prop :=
  ∃ A B,∃ (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B),
    ∃ (u κ : (relativeModel Z A).Domain) (v b : (relativeModel Z B).Domain),
      (relativeModel Z A).IsOmega u ∧ (relativeModel Z A).mem u κ ∧
      (relativeModel Z A).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z s.transitive))) κ ∧
      (relativeModel Z A).IsLimitCardinal (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z s.transitive))) κ ∧
      (relativeModel Z B).IsOmega v ∧
      (relativeModel Z B).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) b v ∧
      κ.val=b.val

theorem strong_column_limit {S P x : M.Domain} (c : RelativeStrongLimitColumn Z S P x) :
    RelativeFirstLimitColumn Z S P x := by
  obtain ⟨A,B,s,t,u,κ,v,b,uw,uk,strong,lim,vw,first,same⟩ := c
  exact ⟨A,B,s,t,u,κ,v,b,uw,uk,lim,vw,first,same⟩

include Z in
theorem native_limit_adapter {w S P x A B : M.Domain}
    (hw : M.IsOmega w) (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B)
    (CW : (relativeModel Z A).Models ZFC)
    (u κ : (relativeModel Z A).Domain) (v b : (relativeModel Z B).Domain)
    (uw : (relativeModel Z A).IsOmega u) (uk : (relativeModel Z A).mem u κ)
    (vw : (relativeModel Z B).IsOmega v)
    (first : (relativeModel Z B).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) b v)
    (same : κ.val=b.val) (ct : M.CardinalLessOrEqual J κ.val w)
    (cover : ∀ α P,(relativeModel Z A).mem α κ → (relativeModel Z A).IsPowerSetOf P α →
      ∃ C : (relativeModel Z B).Domain,
        (relativeModel Z B).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) C v ∧
        ∀ p,(relativeModel Z A).mem p P → M.mem p.val C.val)
    (transfer : ∀ c : (relativeModel Z A).Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset c.val η → ∃ d : (relativeModel Z B).Domain,d.val=c.val) :
    RelativeStrongLimitColumn Z S P x := by
  let W := relativeModel Z A
  let Q := relativeModel Z B
  let VQ := la_model_zf_l B Z t.transitive
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩
  let h : FullMap Q M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  obtain ⟨strong,lim⟩ := relative_strong_limit_of_column_cover Z VQ CW e h hw vw first same ct cover transfer
  exact ⟨A,B,s,t,u,κ,v,b,uw,uk,strong,lim,vw,first,same⟩

#print axioms native_limit_adapter
end UltimateL.RouteCol
