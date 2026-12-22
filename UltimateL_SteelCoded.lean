import UltimateL_SteelCountableProof

/-!
# Subsets of a countably coded carrier are in the collapse range

`realCover_subset_omega` covers subsets of `ω` (the `i`-image of `N`'s omega).
Here a carrier `X : N.Domain` is coded into `ω` by an `N`-set injection
`eN : X → ω`. From that coding, every subset of `i.map X` is still in the
range of the collapse `i`.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

section Coded

variable {N : Structure.{u}} {D : Structure.{v}} (ZN : N.Models ZF) (ZD : D.Models ZF)
    (i : FullMap N D) {w : N.Domain}

include ZN ZD in
/-- If `X` is countably coded in `N` by a set injection `eN : X → ω`, then every
subset of `i.map X` is in the range of the collapse, assuming real coverage. -/
theorem realCover_subset_coded
    (hRC : RealCover i w)
    {d e : D.Domain} (hd : D.mem d (i.map w)) (he : D.mem e (i.map w)) (hde : d ≠ e)
    (X : N.Domain) (eN : N.Domain)
    (himg : ∀ a, N.mem a X → ∃ n, N.mem n w ∧ Rd_entry_d a n eN)
    (hinj : ∀ a a' n, N.mem a X → N.mem a' X →
      Rd_entry_d a n eN → Rd_entry_d a' n eN → a = a')
    (hpair : ∀ p, N.mem p eN → ∃ a b, KPair_d N p a b)
    {S : D.Domain} (hsub : D.MemberSubset S (i.map X)) :
    ∃ s : N.Domain, i.map s = S := by
  classical
  -- T := the image of S under i.map eN, a subset of i.map w in D.
  let eD : D.Domain := i.map eN
  obtainₛ T, hT := ⟪n ∈ i.map w | ∃ x, (x ∈ S ∧ rd_entry0_sat_l(x, n, eD))⟫
    using (kp_pair_l (ZF.modelsKP ZD))
  have hTsub : D.MemberSubset T (i.map w) := fun n hn => (hT n).mp hn |>.1
  obtain ⟨s0, hs0⟩ := realCover_subset_omega ZN ZD i hRC hd he hde hTsub
  -- s := the preimage of s0 under eN, a subset of X in N.
  obtainₛ s, hs := ⟪a ∈ X | ∃ n, (rd_entry0_sat_l(a, n, eN) ∧ n ∈ s0)⟫
    using (kp_pair_l (ZF.modelsKP ZN))
  refine ⟨s, ?_⟩
  apply ZD.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := (i.full s y).mp hy
    obtain ⟨haX, n, hna, hns0⟩ := (hs a).mp ha
    have hnT : D.mem (i.map n) T := by
      rw [← hs0]; exact i.mem.mpr hns0
    obtain ⟨_, x, hxS, hxn⟩ := (hT (i.map n)).mp hnT
    -- x ∈ S and i.map eN sends x to i.map n; compare with i.map eN(a) = i.map n.
    have hnaD : Rd_entry_d (i.map a) (i.map n) (i.map eN) :=
      (image_entries_l i.map i.full hpair (i.map a) (i.map n)).mpr ⟨a, n, hna, rfl, rfl⟩
    have hxD : Rd_entry_d x (i.map n) (i.map eN) := hxn
    obtain ⟨u, v, huv, hu, hv⟩ :=
      (image_entries_l i.map i.full hpair x (i.map n)).mp hxD
    have hv' : v = n := i.inj hv
    rw [hv'] at huv
    have huX : N.mem u X := i.mem.mp (hsub (i.map u) (by rwa [← hu] at hxS))
    have hu' : u = a := hinj u a n huX haX huv hna
    have hxeq : x = i.map a := by rw [← hu, hu']
    rwa [hxeq] at hxS
  · intro hy
    have hyX : D.mem y (i.map X) := hsub y hy
    obtain ⟨a, haX, rfl⟩ := (i.full X y).mp hyX
    obtain ⟨n, hnw, hna⟩ := himg a haX
    have hnaD : Rd_entry_d (i.map a) (i.map n) (i.map eN) :=
      (image_entries_l i.map i.full hpair (i.map a) (i.map n)).mpr ⟨a, n, hna, rfl, rfl⟩
    have hnT : D.mem (i.map n) T := by
      exact (hT (i.map n)).mpr ⟨i.mem.mpr hnw, i.map a, hy, hnaD⟩
    have hn0 : N.mem n s0 := by
      apply i.mem.mp; rw [hs0]; exact hnT
    exact (i.full s (i.map a)).mpr ⟨a, (hs a).mpr ⟨haX, n, hna, hn0⟩, rfl⟩

end Coded

#print axioms realCover_subset_coded
#check realCover_subset_coded
end UltimateL.Sealing
