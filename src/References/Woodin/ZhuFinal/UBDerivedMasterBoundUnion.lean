import UBDerivedPrikryCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpMaxBound / vpMaxBound_m (A B s c) in M :=
  ⟪∃ a b,rd_entry0_sat_l(s,a,A) ∧ rd_entry0_sat_l(s,b,B)∧
    (∀ i,i∈c↔i∈a∨i∈b)⟫

include Z in
/-- One actual master can preserve both the countable Vopěnka
bound and independent Woodin/initial-segment bounds on every stem.
No increasingness or OD of either table is silently required. -/
theorem vp_master_bound_union {w F I₀ I₁ A B : M.Domain}
    (af : M.IsSetFunctionFromTo J A F I₀)
    (bf : M.IsSetFunctionFromTo J B F I₁)
    (ac : ∀ s a,Rd_entry_d s a A→M.IsOrdinal a∧
      ∃ E,M.IsSetFunctionFromTo J E w a∧M.IsSetSurjectiveOnto J E w a)
    (bc : ∀ s b,Rd_entry_d s b B→M.IsOrdinal b∧
      ∃ E,M.IsSetFunctionFromTo J E w b∧M.IsSetSurjectiveOnto J E w b) :
    ∃ C I,M.IsSetFunctionFromTo J C F I ∧
      (∀ s c,Rd_entry_d s c C→M.IsOrdinal c∧
        ∃ E,M.IsSetFunctionFromTo J E w c∧M.IsSetSurjectiveOnto J E w c) ∧
      (∀ s c a,Rd_entry_d s c C→Rd_entry_d s a A→M.MemberSubset a c) ∧
      (∀ s c b,Rd_entry_d s c C→Rd_entry_d s b B→M.MemberSubset b c) := by
  obtainₛ I,ir := ⟪I₀ ∪ I₁⟫
  obtainₛ (point) C,cf,cr := ⟪s∈F ↦ c∈I | VpMaxBound(A,B,s,c)⟫ using J
  case value =>
    intro s sf
    obtain ⟨a,ai,sa⟩ := af.2.2 s sf
    obtain ⟨b,bi,sb⟩ := bf.2.2 s sf
    have ao := (ac s a sa).1
    have bo := (bc s b sb).1
    have unique c c' : (∀ i,M.mem i c↔M.mem i a∨M.mem i b) →
        VpMaxBound (M:=M) A B s c'→c=c' := by
      intro read
      rintro ⟨a',b',sa',sb',read'⟩
      obtain rfl := af.1.2 s a a' sa sa'
      obtain rfl := bf.1.2 s b b' sb sb'
      exact Z.1.eq_of_same_members c c' fun i=>(read i).trans (read' i).symm
    rcases KP.ordinal_trichotomy_l K ao bo with eq|lt|gt
    · subst b
      have eq i : M.mem i a↔M.mem i a∨M.mem i a := ⟨Or.inl,fun h=>h.elim id id⟩
      exact ⟨a,(ir a).mpr (.inl ai),⟨a,a,sa,sb,eq⟩,fun z=>unique a z eq⟩
    · have eq i : M.mem i b↔M.mem i a∨M.mem i b :=
        ⟨Or.inr,fun h=>h.elim (bo.transitive a lt i) id⟩
      exact ⟨b,(ir b).mpr (.inr bi),⟨a,b,sa,sb,eq⟩,fun z=>unique b z eq⟩
    · have eq i : M.mem i a↔M.mem i a∨M.mem i b :=
        ⟨Or.inl,fun h=>h.elim id (ao.transitive b gt i)⟩
      exact ⟨a,(ir a).mpr (.inl ai),⟨a,b,sa,sb,eq⟩,fun z=>unique a z eq⟩
  refine ⟨C,I,cf,?_,?_,?_⟩
  · intro s c sc
    obtain ⟨_,a,b,sa,sb,read⟩ := (cr s c).mp sc
    obtain ⟨ao,ea⟩ := ac s a sa
    obtain ⟨bo,eb⟩ := bc s b sb
    rcases KP.ordinal_trichotomy_l K ao bo with eq|lt|gt
    · subst b
      have eq : c=a := Z.1.eq_of_same_members c a fun i=>(read i).trans ⟨fun h=>h.elim id id,Or.inl⟩
      exact eq.symm ▸ ⟨ao,ea⟩
    · have eq : c=b := Z.1.eq_of_same_members c b fun i=>(read i).trans ⟨fun h=>h.elim (bo.transitive a lt i) id,Or.inr⟩
      exact eq.symm ▸ ⟨bo,eb⟩
    · have eq : c=a := Z.1.eq_of_same_members c a fun i=>(read i).trans ⟨fun h=>h.elim id (ao.transitive b gt i),Or.inl⟩
      exact eq.symm ▸ ⟨ao,ea⟩
  · intro s c a sc sa i ia
    obtain ⟨_,a',b,sa',sb,read⟩ := (cr s c).mp sc
    obtain rfl := af.1.2 s a a' sa sa'
    exact (read i).mpr (.inl ia)
  · intro s c b sc sb i ib
    obtain ⟨_,a,b',sa,sb',read⟩ := (cr s c).mp sc
    obtain rfl := bf.1.2 s b b' sb sb'
    exact (read i).mpr (.inr ib)

#print axioms vp_master_bound_union
end UltimateL.HODSeat.RelativeDegree.Vopenka
