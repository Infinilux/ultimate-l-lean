import UltimateL_Woodin44SectionNameDomain
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! Fixed names. The support of an *individual* old node is a set of
finite natural words. Same reals suffices to return the entire support
to the original N simultaneously for every negative real. There is
no assertion that the assignment node ↦ support belongs to N. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N D : Structure.{0}} (W : N.Models ZF) (Z : D.Models ZF) (e : FullMap N D)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate SupportBit / supportBit_m (h A i) in D :=
  ⟪∃ a ∈ A, rd_entry0_sat_l(a,i,h)⟫

/-- A literal subset of an old internally countable set descends,
including when the models have externally nonstandard natural numbers. -/
theorem gh_subset_of_countable_same_reals {w R S : N.Domain}
    (real : Baire_d I w R) (bD : Baire_d J (e.map w) (e.map R))
    (ct : N.CardinalLessOrEqual I S w) {A : D.Domain} (sub : D.MemberSubset A (e.map S)) :
    ∃ r : N.Domain, N.mem r R ∧ ∃ a : N.Domain, e.map a=A := by
  obtain ⟨h,hi⟩ := ct
  have hiD : D.IsSetInjectionFromTo J (e.map h) (e.map S) (e.map w) :=
    image_injection_l e.map e.inj e.full hi
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨o,suc,ow⟩ := real.1.1.2 z zw
  have ne : z≠o := fun h => zero z (h ▸ suc.predecessor_mem)
  let h' := e.map h
  let w' := e.map w
  let o' := e.map o
  let z' := e.map z
  obtainₛ (point) r,fr,read := ⟪i ∈ w' ↦ t ∈ w' |
    (SupportBit(h',A,i) ∧ t = o') ∨ (¬ SupportBit(h',A,i) ∧ t = z')⟫ using J
  case value =>
    intro i iw
    by_cases bit : SupportBit h' A i
    · exact ⟨o',e.mem.mpr ow,.inl ⟨bit,rfl⟩,fun _ x => x.elim (fun yes => yes.2.symm) (fun no => (no.1 bit).elim)⟩
    · exact ⟨z',e.mem.mpr zw,.inr ⟨bit,rfl⟩,fun _ x => x.elim (fun yes => (bit yes.1).elim) (fun no => no.2.symm)⟩
  obtain ⟨r₀,rR,rfl⟩ := (e.full R r).mp ((bD.2 r).mpr fr)
  obtainₛ a,cut := ⟪t ∈ S | ∃ i ∈ w, rd_entry0_sat_l(t,i,h) ∧ rd_entry0_sat_l(i,o,r₀)⟫
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have hit (t : N.Domain) (ts : N.mem t S) : N.mem t a ↔ D.mem (e.map t) A := by
    obtain ⟨i,iw,ti⟩ := hi.1.2.2 t ts
    have si := (rd t i h).mp ti
    constructor
    · intro ta
      obtain ⟨_,j,_,tj,jr⟩ := (cut t).mp ta
      have ji := hi.1.1.2 t j i tj ti
      subst j
      rcases ((read _ _).mp ((rd i o r₀).mp jr)).2 with ⟨⟨v,vA,vi⟩,_⟩ | ⟨_,falseEq⟩
      · exact hiD.2 v (e.map t) (e.map i) vi si ▸ vA
      · exact (ne (e.inj falseEq).symm).elim
    · intro tA
      exact (cut t).mpr ⟨ts,i,iw,ti,(rd i o r₀).mpr ((read _ _).mpr
        ⟨e.mem.mpr iw,.inl ⟨⟨e.map t,tA,si⟩,rfl⟩⟩)⟩
  refine ⟨r₀,rR,a,Z.1.eq_of_same_members _ _ fun t => ⟨?_,?_⟩⟩
  · intro ta
    obtain ⟨v,va,rfl⟩ := (e.full a t).mp ta
    exact (hit v ((cut v).mp va).1).mp va
  · intro tA
    obtain ⟨v,vs,rfl⟩ := (e.full S t).mp (sub t tA)
    exact e.mem.mpr ((hit v vs).mpr tA)

set_predicate ConeSupport / coneSupport_m (w Q K₀ a s) in D using J :=
  ⟪∃ k ∈ w, ∃ h ∈ K₀, fn0_sat_l(k,Q,h) ∧ a ⊆ h ∧
    Formula.satisfies_isLeftFunctionProjection_iff(s,h,k,w)⟫

/-- The word is in the returned native set iff it really is the
left projection of a node of the supplied core extending a.
No graph selecting labels or nodes needs to descend. -/
theorem section_cone_support_in_original {w R : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R)) (Q K₀ a : D.Domain) :
    ∃ S P : N.Domain, Fseq_space_d I w w S ∧ N.MemberSubset P S ∧
      ∀ s, D.mem s (e.map P) ↔ D.mem s (e.map S) ∧ ConeSupport Z (e.map w) Q K₀ a s := by
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  obtain ⟨S,fs,small⟩ := ZF.fseq_countable_space_l I W real.1 ⟨id,bi⟩
  let w' := e.map w
  let S' := e.map S
  obtainₛ P',cut := ⟪s ∈ S' | ConeSupport(w',Q,K₀,a,s)⟫ using J
  obtain ⟨_,_,P,eq⟩ := gh_subset_of_countable_same_reals W Z e real upper small
    (show D.MemberSubset P' (e.map S) from fun s hs => ((cut s).mp hs).1)
  exact ⟨S,P,fs,(image_subset_iff_l e.map e.inj e.full).mp (eq.symm ▸
    (show D.MemberSubset P' (e.map S) from fun s hs => ((cut s).mp hs).1)),eq.symm ▸ cut⟩

#print axioms gh_subset_of_countable_same_reals
#print axioms section_cone_support_in_original
end UltimateL.Intro.RankMarker