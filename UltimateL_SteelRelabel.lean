import UltimateL_SteelExtRep

/-! The finite-string numbering is interchangeable. The permutation and
all reindexed measure and ordinal-function tables are internal sets. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SameLabel / sameLabel_m (Q Q' n n') in M :=
  ⟪∃ s, rd_entry0_sat_l(n,s,Q) ∧ rd_entry0_sat_l(n',s,Q')⟫

include Z in
theorem exists_label_permutation {w Q Q' : M.Domain}
    (labels : Labels (M := M) w Q) (labels' : Labels (M := M) w Q') :
    ∃ e, M.IsSetBijectionFromTo I e w w ∧
      ∀ n n', M.mem n w → (Rd_entry_d (M := M) n n' e ↔ SameLabel (M := M) Q Q' n n') := by
  obtain ⟨U,f⟩ := labels.1
  obtain ⟨U',f'⟩ := labels'.1
  have matchOne {a b P Q} (fP : Fn0_d (M := M) w a P)
      (fQ : Fn0_d (M := M) w b Q) (lP : Labels (M := M) w P) (lQ : Labels (M := M) w Q)
      (n : M.Domain) (hn : M.mem n w) :
      ∃ n', M.mem n' w ∧ SameLabel (M := M) P Q n n' ∧
        ∀ m, SameLabel (M := M) P Q n m → n' = m := by
    obtain ⟨s,_,ns⟩ := fP.2.1 n hn
    obtain ⟨n',hn',n's⟩ := (lQ.2.1 s).mp ((lP.2.1 s).mpr ⟨n,hn,ns⟩)
    refine ⟨n',hn',⟨s,ns,n's⟩,?_⟩
    rintro m ⟨t,nt,mt⟩
    obtain rfl := unique_edge fP nt ns
    exact lQ.2.2 _ _ _ n's mt
  obtainₛ (point) e, fn, graph := ⟪n ∈ w ↦ n' ∈ w | SameLabel(Q,Q',n,n')⟫ using I
  case value => exact matchOne f f' labels labels'
  refine ⟨e,⟨⟨fn,?_⟩,?_⟩,?_⟩
  · intro n m k nk mk
    obtain ⟨_,s,ns,ks⟩ := (graph n k).mp nk
    obtain ⟨_,t,mt,kt⟩ := (graph m k).mp mk
    obtain rfl := unique_edge f' kt ks
    exact labels.2.2 _ _ _ ns mt
  · intro k hk
    obtain ⟨n,hn,⟨s,ks,ns⟩,_⟩ := matchOne f' f labels' labels k hk
    exact ⟨n,hn,(graph n k).mpr ⟨hn,s,ns,ks⟩⟩
  · intro n n' hn
    exact (graph n n').trans (and_iff_right hn)

theorem SameLabel.step_iff {Q Q' x n m n' m' w U V : M.Domain}
    (f : Fn0_d (M := M) w U Q) (f' : Fn0_d (M := M) w V Q')
    (hn : SameLabel (M := M) Q Q' n n') (hm : SameLabel (M := M) Q Q' m m') :
    Step (M := M) Q x n m ↔ Step (M := M) Q' x n' m' := by
  obtain ⟨s,ns,n's⟩ := hn
  obtain ⟨t,mt,m't⟩ := hm
  constructor
  · rintro ⟨a,b,na,mb,rest⟩
    have eq₁ := unique_edge f na ns
    have eq₂ := unique_edge f mb mt
    exact ⟨a,b,eq₁.symm ▸ n's,eq₂.symm ▸ m't,rest⟩
  · rintro ⟨a,b,na,mb,rest⟩
    have eq₁ := unique_edge f' na n's
    have eq₂ := unique_edge f' mb m't
    exact ⟨a,b,eq₁.symm ▸ ns,eq₂.symm ▸ mt,rest⟩

#print axioms exists_label_permutation
#print axioms SameLabel.step_iff
end UltimateL.Sealing.Measure
