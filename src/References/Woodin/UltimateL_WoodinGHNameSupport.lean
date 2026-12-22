import UltimateL_WoodinGHGraphBasis

/-! Countability of every variable used to read graph names. Internal
covers are constructed without requiring choice in the relative model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
include Z

theorem gh_counted_subset {ω U x : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (small : M.CardinalLessOrEqual J U ω)
    (sub : M.MemberSubset x U) : Kh_counted_d ω x := by
  obtain ⟨V,t,⟨e,fn,inj⟩,_,xV⟩ := countable_transitive_insert Z hw tr small sub
  exact ⟨V,e,t,xV,fn0_of_function_l (ZF.modelsKP Z) fn,fun a _ b _ i _ => inj a b i⟩

theorem gh_counted_range {ω T h : M.Domain} (hw : M.IsOmega ω)
    (hh : Kh_counted_d ω h) (onto : M.IsSetSurjectiveOnto J h ω T) : Kh_counted_d ω T := by
  obtain ⟨U,e,tr,hu,fn,one⟩ := hh
  have f := fn0_function_l (ZF.modelsKP Z) fn
  refine gh_counted_subset Z hw tr ⟨e,f,?_⟩ ?_
  · exact fun a b i ai bi => one a (f.input_mem_of_pairMember ai) b (f.input_mem_of_pairMember bi)
      i (f.output_mem_of_pairMember ai) ai bi
  · intro x xt
    obtain ⟨i,_,p,⟨s,d,_,pair,read⟩,ph⟩ := onto x xt
    have du := tr p (tr h hu p ph) d ((read d).mpr (.inr rfl))
    exact tr d du x ((pair x).mpr (.inr rfl))

theorem gh_iso_support {ω z f g b D T F x : M.Domain} (hw : M.IsOmega ω)
    (iso : Kc_iso_d ω z f g b D T F x) :
    Kh_counted_d ω D ∧ Kh_counted_d ω T ∧ Kh_counted_d ω F ∧ Kh_counted_d ω x := by
  let k := ZF.modelsKP Z
  obtain ⟨e,cover⟩ := iso.cover_kp_l k
  have fn := fn0_function_l k cover.2.2.1
  have tSmall : M.CardinalLessOrEqual J T ω :=
    ⟨e,fn,fun a b i ai bi => cover.2.2.2 a (fn.input_mem_of_pairMember ai)
      b (fn.input_mem_of_pairMember bi) i (fn.output_mem_of_pairMember ai) ai bi⟩
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J ω
  have wSmall : M.CardinalLessOrEqual J ω ω := ⟨id,inj⟩
  refine ⟨gh_counted_subset Z hw (hw.transitive k) wSmall iso.1,
    gh_counted_subset Z hw cover.1 tSmall (fun _ h => h),?_,T,e,cover⟩
  obtainₛ U,hu := ⟪ω ∪ T⟫
  have tr : M.TransitiveSet U := by
    intro a ha y hy
    apply (hu y).mpr
    exact ((hu a).mp ha).imp (fun aw => hw.transitive k a aw y hy) (fun at' => cover.1 a at' y hy)
  obtain ⟨V,tv,sv,_,cp⟩ := countable_pair_enclosure Z hw tr
    (ZF.countable_union_two_l J Z hw wSmall tSmall hu)
  apply gh_counted_subset Z hw tv sv
  intro p pf
  obtain ⟨a,ad,c,ct,kp⟩ := iso.2.2.2.2.1.1 p pf
  exact cp p a c ((hu a).mpr (.inl (iso.1 a ad))) ((hu c).mpr (.inr ct)) kp

#print axioms gh_counted_range
#print axioms gh_iso_support
end UltimateL.Intro.RankMarker
