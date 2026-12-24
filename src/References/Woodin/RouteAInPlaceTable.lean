import YesMetaZFC.Model.SetTheory.Internal.Theory

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Internal Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {X R E F m H i c Y P w : M.Domain}

/-- Evaluate an instruction against the virtual prefix H restricted to row r.
Only row lookups are masked; no prefix set or external recursion is used. -/
def MaskedArg (k : Nat) (r X R H f i j : M.Domain) : Prop :=
  match k with
  | 0 => ∃ x y, M.PairMember I i x f ∧ M.PairMember I j y f ∧ M.PairMember I x y R
  | 1 => ∃ x, M.PairMember I i x f ∧ M.PairMember I j x f
  | 2 => ∃ A B, (M.mem i r ∧ M.PairMember I i A H) ∧
      (M.mem j r ∧ M.PairMember I j B H) ∧ ¬ (M.mem f A ∨ M.mem f B)
  | _ => ∃ A, (M.mem j r ∧ M.PairMember I j A H) ∧
      ∃ x g, M.mem x X ∧ Senv_update_d I f i x g ∧ M.mem g A

def MaskedNode (r X R H c f : M.Domain) : Prop :=
  ∃ k : Fin 4, ∃ i j, Sop_d I k.val c i j ∧ MaskedArg I k.val r X R H f i j

theorem masked_node_iff (rs : M.IsRestrictionOf I P H i) (f : M.Domain) :
    Snode_d I X R P c f ↔ MaskedNode I i X R H c f := by
  apply exists_congr; intro k; apply exists_congr; intro a; apply exists_congr; intro b
  apply and_congr_right; intro _
  have aux (v x : M.Domain) := rs.2 v x
  rcases k.val with _ | (_ | (_ | t))
  · rfl
  · rfl
  · exact exists_congr fun A => exists_congr fun B =>
      and_congr (aux a A) (and_congr (aux b B) Iff.rfl)
  · exact exists_congr fun A => and_congr (aux b A) Iff.rfl

/-- This formula checks a single whole table in place.  Its semantic verifier
needs no restrictions to be elements of a hull: all rows are read from H. -/
def InPlaceRows (X R E F m H : M.Domain) : Prop :=
  M.IsSequenceOfLength I H m ∧
  ∀ i, M.mem i m → ∀ Y, M.PairMember I i Y H → ∀ f,
    M.mem f Y ↔ M.mem f E ∧
      ∃ c, M.PairMember I i c F ∧ MaskedNode I i X R H c f

theorem restrict_domain (seq : M.IsSequenceOfLength I H m)
    (im : M.mem i m) (rs : M.IsRestrictionOf I P H i) : M.IsDomainOf I i P := by
  intro j
  constructor
  · intro ji
    obtain ⟨v,jv⟩ := (seq.2.2 j).mp (seq.1.transitive i im j ji)
    exact ⟨v,(rs.2 j v).mpr ⟨ji,jv⟩⟩
  · rintro ⟨v,jp⟩
    exact ((rs.2 j v).mp jp).1

private theorem step_iff (ex : Extensional M) (dom : M.IsDomainOf I i P)
    (rs : M.IsRestrictionOf I P H i) :
    Seval_step_d I X R E F P Y ↔
    ∀ f, M.mem f Y ↔ M.mem f E ∧ ∃ c, M.PairMember I i c F ∧
        MaskedNode I i X R H c f := by
  have eq (f : M.Domain) : Seval_at_d I X R F P f ↔
      ∃ c, M.PairMember I i c F ∧ MaskedNode I i X R H c f := by
    constructor
    · rintro ⟨j,c,jp,jc,nd⟩
      obtain rfl := jp.eq ex dom
      exact ⟨c,jc,(masked_node_iff I rs f).mp nd⟩
    · rintro ⟨c,ic,nd⟩
      exact ⟨i,c,dom,ic,(masked_node_iff I rs f).mpr nd⟩
  exact forall_congr' fun f => iff_congr Iff.rfl (and_congr Iff.rfl (eq f))

/-- No KP/ZF hypothesis, and the time m is the structure's ordinal,
never an external natural number. -/
theorem native_implies_inplace (ex : Extensional M) (tab : Seval_d I X R E F m H) :
    InPlaceRows I X R E F m H := by
  refine ⟨tab.1,fun i im Y iy => ?_⟩
  obtain ⟨P,rs,step⟩ := tab.2 i im Y iy
  exact (step_iff I ex (restrict_domain I tab.1 im rs) rs).mp step

/-- Prefix existence is a real residual hypothesis and must come
from the local rudimentary restriction operation, not ambient ZF. -/
theorem inplace_implies_native (ex : Extensional M) (tab : InPlaceRows I X R E F m H)
    (hasPrefix : ∀ i, M.mem i m → ∃ P, M.IsRestrictionOf I P H i) :
    Seval_d I X R E F m H := by
  refine ⟨tab.1,fun i im Y iy => ?_⟩
  obtain ⟨P,rs⟩ := hasPrefix i im
  exact ⟨P,rs,(step_iff I ex (restrict_domain I tab.1 im rs) rs).mpr (tab.2 i im Y iy)⟩

#print axioms native_implies_inplace
#print axioms inplace_implies_native
end UltimateL.RouteA
