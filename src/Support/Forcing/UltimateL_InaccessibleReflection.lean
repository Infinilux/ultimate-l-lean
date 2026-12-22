import UltimateL_CollapseUpsilon

/-!
# The inaccessible cardinal in the local model

Regularity reflects down a membership-full embedding by bounding
a purported short cofinal sequence in the larger universe. Strong
limitness uses just the inclusion of the smaller power set in the
actual one. Neither power-set preservation nor elementarity of that
embedding is assumed.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {D : Structure.{v}} {N : Structure.{w}}
    {a : M.Domain} (C : M.Models ZFC) (z : D.Models ZF)
    (i : M.Domain → D.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, D.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "L" => ZF.modelsKP z
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "J" => kp_pair_l (ZF.modelsKP z)

include ii fi C

theorem regular_below (reg : D.IsRegularCardinal J (i a)) : M.IsRegularCardinal I a := by
  have card := KP.kp_cardinal_reflect_l K L i ii fi reg.isCardinal
  have lim := (KP.kp_limit_image_l K L i ii fi).mpr reg.isLimitOrdinal
  refine ⟨card,lim.hasCofinalOrdinalSequence_self Z I,?_⟩
  rintro b ⟨f,seq⟩
  rcases KP.ordinal_trichotomy_l K card.1 seq.isIncreasing.1.1.1 with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  exfalso
  have fn := KP.kp_function_from_to_image_l K L i ii fi seq.isSetFunctionFromTo
  obtain ⟨t,ta,small⟩ := ZF.ord_range_bound_l J z reg ((image_member_l i ii fi).mpr gt)
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  obtain ⟨u,ua,rfl⟩ := (fi a t).mp ta
  obtain ⟨R,ran,un⟩ := seq.isLimit.2.2
  obtain ⟨y,yr,uy⟩ := (un u).mp ua
  obtain ⟨x,xy⟩ := (ran y).mp yr
  have yu := (image_member_l i ii fi).mp
    (small.output_mem_of_pairMember (KP.kp_edge_image_l K L i ii fi xy))
  exact KP.mem_irrefl_d K u ((card.1.mem ua).transitive _ yu _ uy)

theorem strong_below (strong : D.IsStrongLimitCardinal J (i a)) :
    M.IsStrongLimitCardinal I a := by
  have card := KP.kp_cardinal_reflect_l K L i ii fi strong.1
  refine ⟨card,?_⟩
  intro b ba P pow
  have no : ¬ M.CardinalLessOrEqual I a P := by
    rintro ⟨f,inj⟩
    obtain ⟨Q,pow'⟩ := ZF.exists_powerSet z (i b)
    have sub : D.MemberSubset (i P) Q := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := (fi P x).mp hx
      exact (pow' _).mpr ((image_subset_iff_l i ii fi).mpr ((pow y).mp hy))
    obtain ⟨q,lt,g,sm⟩ := ZF.ordinal_small_bound_l J z strong.1.1
      (strong.2 _ ((image_member_l i ii fi).mpr ba) Q pow')
    obtain ⟨l,incl⟩ := ZF.exists_inclusionInjection z J sub
    obtain ⟨r,chain⟩ := ZF.exists_compositionInjection z J
      (KP.kp_injection_image_l K L i ii fi inj) incl
    exact ZF.cardinal_not_le_member_l J z strong.1 lt (ZF.exists_compositionInjection z J chain sm)
  obtain ⟨k,ck,_,bij⟩ := ZFC.cardinal_rep_l I C P
  have lt : M.mem k a := by
    rcases KP.ordinal_trichotomy_l K ck.1 card.1 with eq|lt|gt
    · exact (no ⟨_,eq ▸ bij.1⟩).elim
    · exact lt
    obtain ⟨f,inc⟩ := ZF.exists_inclusionInjection Z I (ck.1.transitive a gt)
    exact (no (ZF.exists_compositionInjection Z I inc bij.1)).elim
  obtain ⟨_,rev⟩ := ZF.exists_inverseBijection Z I bij
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive k lt)
  exact ⟨ZF.exists_compositionInjection Z I rev.1 inc,fun eq =>
    (eq.symm Z I).elim fun f h => no ⟨f,h.1⟩⟩


/-- Reflect the two inaccessible-cardinal clauses along the inverse of
the Mostowski collapse. The embeddings here play very different roles. -/
theorem local_inaccessible (c : N.Models ZF) {j : N.Domain → M.Domain}
    (pe : Pe_d («M» := N) («N» := M) j) (δ : N.Domain)
    (reg : D.IsRegularCardinal J (i (j δ)))
    (strong : D.IsStrongLimitCardinal J (i (j δ))) :
    N.IsRegularCardinal (kp_pair_l (ZF.modelsKP c)) δ ∧
    N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP c)) δ := by
  let ρ : Env N 1 := ⟨fun _ => δ, fun _ => δ⟩
  let Ic := kp_pair_l (ZF.modelsKP c)
  constructor
  · exact (Formula.satisfies_isRegularCardinal_iff Ic c.1 ρ .newest).mp
      ((pe _ (Formula.isRegularCardinal_freeClosed kpair_convention_l .newest rfl) ρ).mpr
        ((Formula.satisfies_isRegularCardinal_iff I Z.1 (image_env_l j ρ) .newest).mpr
          (regular_below C z i ii fi reg)))
  · exact (Formula.satisfies_isStrongLimitCardinal_iff Ic c.1 ρ .newest).mp
      ((pe _ (Formula.isStrongLimitCardinal_freeClosed kpair_convention_l .newest rfl) ρ).mpr
        ((Formula.satisfies_isStrongLimitCardinal_iff I Z.1 (image_env_l j ρ) .newest).mpr
          (strong_below C z i ii fi strong)))

end UltimateL.Seed
