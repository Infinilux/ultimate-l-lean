import UBOrdCoherentClock
import UltimateL_WoodinGHCofinalPartition
import UltimateL_WoodinGHMartinTwoSuslin
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Use the original library's unconditional weak-partition supply
below Theta. No extra regular/partition inputs to this theorem. -/
theorem gh_existing_weak_supply {w R θ γ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (γθ : M.mem γ θ) :
    ∀ P, M.mem P θ → ∃ k, M.mem w k ∧ M.mem P k ∧ M.mem γ k ∧
      M.IsRegularCardinal J k ∧ GhWeakPartition Z w k := by
  have merge {a b} (ah : M.mem a θ) (bt : M.mem b θ) :
      ∃ ν,M.mem ν θ ∧ (a=ν ∨ M.mem a ν) ∧ (b=ν ∨ M.mem b ν) := by
    rcases th.1.compare_eq_l Z.1 ah bt with eq|ab|ba
    · exact ⟨b,bt,.inl eq,.inl rfl⟩
    · exact ⟨b,bt,.inr ab,.inl rfl⟩
    · exact ⟨a,ah,.inl rfl,.inr ba⟩
  obtain ⟨q,_,_,wq,qt,_⟩ := gh_reflecting_ranks Z real th γθ R
  have wθ := th.1.transitive q qt w wq
  intro P pt
  obtain ⟨ν,nt,pn,gn⟩ := merge pt γθ
  obtain ⟨ν',nt',nn,wn⟩ := merge nt wθ
  obtain ⟨k,nk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν' nt'
  have o := reg.isCardinal.1
  have lift {a b} (ab : a=b ∨ M.mem a b) (bk : M.mem b k) : M.mem a k :=
    ab.elim (fun eq=>eq.symm ▸ bk) (fun h=>o.transitive b bk a h)
  exact ⟨k,lift wn nk,lift pn (lift nn nk),lift gn (lift nn nk),reg,weak⟩

/-- Every actual SCS subset of Baire space has a high-completeness
homogeneous tree, beyond any specified move alphabet below Theta. -/
theorem gh_scs_high_hom {w R θ γ A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (γθ : M.mem γ θ) (two : GhTwoSuslin Z w R A) :
    ∃ k,M.mem γ k ∧ M.mem w k ∧ HighRawHom Z w k A := by
  obtain ⟨sub,D,P,Q,neg,po,pos,qo,dual⟩ := two
  have dsub : M.MemberSubset D R := fun x xd=>((neg x).mp xd).1
  have comp : ∀ x,M.mem x A ↔ M.mem x R ∧ ¬ M.mem x D := by
    intro x
    exact ⟨fun xa=>⟨sub x xa,fun xd=>((neg x).mp xd).2 xa⟩,
      fun ⟨xr,no⟩=>Classical.byContradiction (fun na=>no ((neg x).mpr ⟨xr,na⟩))⟩
  have dualTwo : GhTwoSuslin Z w R D := ⟨dsub,A,Q,P,comp,qo,dual,po,pos⟩
  have raw := (gh_martin_two_suslin Z real ad dc th dualTwo).2
  exact high_hom_from_raw_complement Z real dc
    (gh_existing_weak_supply Z real ad th γθ) th neg raw

#print axioms gh_cofinal_weak
#print axioms gh_existing_weak_supply
#print axioms gh_scs_high_hom
end UltimateL.HODSeat.UBScaleSource
