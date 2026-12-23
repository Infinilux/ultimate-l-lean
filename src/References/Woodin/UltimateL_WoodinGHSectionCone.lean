import UltimateL_WoodinGHSectionCofinal

/-! Section sizes on a whole signed Wadge cone have a common
bound. It follows that a single sufficiently large section family
dominates a specified set, without assuming a presentation of either. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {I κ : M.Domain} (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)

include real in
theorem gh_real_cover_of_cone (idx : Fseq_space_d J w w I)
    (down : ∀ Y, M.mem Y C → GhSignedReducible Z R I Y E) : GhPoolCover Z R C := by
  obtain ⟨b,basis⟩ := basis_exists Z real
  have eq := basis.reals.1.eq_l Z.1 real.1
  have same : b.T = I := Z.1.eq_of_same_members _ _ fun s => (basis.finite s).trans
    (by rw [eq]; exact (idx s).symm)
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let L := b.E
  let d := b.d
  obtainₛ W,un := ⟪R ∪ C⟫
  obtainₛ G,rel,law := ⟪r,Y ∈ W | r ∈ R ∧ Y ∈ C ∧ GhReadCone(w,R,T,U,V,L,d,E,r,Y)⟫ using J
  refine ⟨G,⟨rel.1,fun r Y B ry rb =>
    gh_read_cone_unique Z basis ((law r Y).mp ry).2.2.2.2 ((law r B).mp rb).2.2.2.2⟩,?_⟩
  intro Y yc
  have red : GhSignedReducible Z R b.T Y E := same.symm ▸ down Y yc
  obtain ⟨r,rr,hit⟩ := gh_read_cone Z basis red
  exact ⟨r,rr,(law r Y).mpr ⟨(un r).mpr (.inl rr),(un Y).mpr (.inr yc),rr,yc,hit⟩⟩

include real ad th sub seed all in
theorem gh_cone_section_cut (idx : Fseq_space_d J w w I) (E : M.Domain) :
    ∃ κ, M.mem κ θ ∧ M.IsRegularCardinal J κ ∧ (∃ i, M.mem i κ) ∧
      ∀ Y B, M.MemberSubset Y R → GhSectionFamily Z w R Y B →
        (∃ p, M.mem p θ ∧ M.CardinalLessOrEqual J B p) → M.CardinalLessOrEqual J κ B →
          ¬ GhSignedReducible Z R I Y E := by
  obtainₛ C,law := ⟪Y ∈ 𝒫(R) | GhRed_d(R,I,Y,E)⟫ using J
  have cov := gh_real_cover_of_cone Z real idx (C := C) (E := E) fun Y yc => ((law Y).mp yc).2
  obtain ⟨η,et,bd⟩ := gh_section_size_bound Z real th sub seed all cov
  obtain ⟨κ,ek,kt,reg,_⟩ := gh_cofinal_weak Z real ad th η et
  refine ⟨κ,kt,reg,⟨η,ek⟩,?_⟩
  rintro Y B yr fam small ⟨_,kb⟩ red
  obtain ⟨_,be⟩ := bd Y B ((law Y).mpr ⟨yr,red⟩) fam small
  obtain ⟨_,ke⟩ := ZF.exists_compositionInjection Z J kb be
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (reg.isCardinal.1.transitive.memberSubset ek)
  exact reg.isCardinal.2 η ek (ZF.equinumerous_of_injections Z J inc ke)

#print axioms gh_real_cover_of_cone
#print axioms gh_cone_section_cut
end UltimateL.Intro.RankMarker
