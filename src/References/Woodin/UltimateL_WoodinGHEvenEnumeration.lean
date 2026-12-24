import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness

/-! The even positions of the *internal* natural number clock can
enumerate any set already enumerated by that same clock. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhEvenHalf / ghEvenHalf_m (w n i) in M using J :=
  ⟪i ∈ w ∧ Formula.satisfies_isOrdinalAddition_iff(n,i,i)⟫

include Z in
private theorem gh_half_unique {w n i j : M.Domain} (hw : M.IsOmega w)
    (iw : M.mem i w) (jw : M.mem j w)
    (ni : M.IsOrdinalAddition J n i i) (nj : M.IsOrdinalAddition J n j j) : i=j := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,so,ow⟩ := hw.1.2 z zw
  obtain ⟨t,st,tw⟩ := hw.1.2 o ow
  have ot := hw.members_areOrdinals K t tw
  have oo := hw.members_areOrdinals K o ow
  have zt := (st z).mpr (.inl so.predecessor_mem)
  have twice {k v} (kw : M.mem k w) : M.IsOrdinalMultiplication J v t k ↔ M.IsOrdinalAddition J v k k := by
    have step {v} (mul : M.IsOrdinalMultiplication J v t k) : M.IsOrdinalAddition J v k k := by
      obtain ⟨r,kr,_⟩ := ZF.ordinalMultiplication_existsUnique Z J k ot
      have eq := Structure.natural_mul_comm Z J hw tw kw mul kr
      subst r
      obtain ⟨p,kp,add⟩ := (ZF.ordinalMultiplication_successor_iff Z J
        (hw.members_areOrdinals K k kw) oo st).mp kr
      exact ZF.ordinalMultiplication_one_right Z J (hw.members_areOrdinals K k kw) ⟨z,hz,so⟩ kp ▸ add
    refine ⟨step,fun add => ?_⟩
    obtain ⟨p,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z J t (hw.members_areOrdinals K k kw)
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z J k (hw.members_areOrdinals K k kw)
    exact (unique p (step mul)).trans (unique v add).symm ▸ mul
  have nw := ZF.ordinalAddition_mem_omega Z J hw iw iw ni
  have divide k (kw : M.mem k w) (nk : M.IsOrdinalAddition J n k k) : M.IsOrdinalDivision J n t k z :=
    ⟨hw.members_areOrdinals K k kw,zt,n,(twice kw).mpr nk,(ZF.ordinalAddition_zero_iff Z J hz).mpr rfl⟩
  obtain ⟨_,_,_,unique⟩ := ZF.ordinalDivision_existsUnique_pair Z J
    (hw.members_areOrdinals K n nw) ot ⟨o,st.predecessor_mem⟩
  exact (unique i z (divide i iw ni)).1.trans (unique j z (divide j jw nj)).1.symm

include Z in
theorem gh_even_clock_half {w O : M.Domain} (hw : M.IsOmega w)
    (parity : Gs_parity_d (M:=M) w O) (sub : M.MemberSubset O w) :
    ∃ B, M.IsSetFunctionFromTo J B O w ∧ M.IsSetSurjectiveOnto J B O w ∧ M.IsSetInjective J B := by
  have turn := (gs_parity_iff_l Z hw).mp parity
  obtainₛ (point) B,bf,read := ⟪n ∈ O ↦ i ∈ w | GhEvenHalf(w,n,i)⟫ using J
  case value =>
    intro n no
    obtain ⟨i,iw,ni⟩ := (turn n (sub n no)).mp no
    exact ⟨i,iw,⟨iw,ni⟩,fun j hj => gh_half_unique Z hw iw hj.1 ni hj.2⟩
  refine ⟨B,bf,?_,?_⟩
  · intro i iw
    obtain ⟨n,ni,_⟩ := ZF.ordinalAddition_existsUnique Z J i (hw.members_areOrdinals K i iw)
    have nw := ZF.ordinalAddition_mem_omega Z J hw iw iw ni
    have no := (turn n nw).mpr ⟨i,iw,ni⟩
    exact ⟨n,no,(read n i).mpr ⟨no,iw,ni⟩⟩
  · intro n m i ni mi
    obtain ⟨_,iw,na⟩ := (read n i).mp ni
    obtain ⟨_,_,ma⟩ := (read m i).mp mi
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z J i (hw.members_areOrdinals K i iw)
    exact (unique n na).trans (unique m ma).symm

theorem gh_even_clock_enumeration {w O Y e : M.Domain} (hw : M.IsOmega w)
    (parity : Gs_parity_d (M:=M) w O) (sub : M.MemberSubset O w)
    (ef : M.IsSetFunctionFromTo J e w Y) (onto : M.IsSetSurjectiveOnto J e w Y) :
    ∃ E, M.IsSetFunctionFromTo J E O Y ∧ M.IsSetSurjectiveOnto J E O Y := by
  obtain ⟨B,bf,bo,_⟩ := gh_even_clock_half Z hw parity sub
  obtainₛ E,xf,read := ⟪e ∘ B⟫ using J via bf, ef
  refine ⟨E,xf,fun y yy => ?_⟩
  obtain ⟨i,iw,iy⟩ := onto y yy
  obtain ⟨n,no,ni⟩ := bo i iw
  exact ⟨n,no,(read n y).mpr ⟨no,i,ni,iy⟩⟩

#print axioms gh_even_clock_enumeration
end UltimateL.Intro.RankMarker
