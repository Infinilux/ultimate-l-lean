import UltimateL_RelativeTrace
import YesMetaZFC.SetTheory.Ord.OrderType

/-! The canonical collapse enumeration of the old real set can be
coded by its induced wellorder, rather than by an external chosen
enumeration. Decode it via the internal ordinal collapse, including
in a different ZF model with the same realized relation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v t
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonOrderEnumeration (A W Ω f : M.Domain) : Prop where
  ordinal : M.IsOrdinal Ω
  bijective : M.IsSetBijectionFromTo J f Ω A
  ordered : ∀ i a j b, Rd_entry_d i a f → Rd_entry_d j b f →
    (Rd_entry_d a b W ↔ M.mem i j)

include Z in
/-- Transporting the comparisons from an ordinal validates the actual
stored relation as a set-coded wellorder, without external WF. -/
theorem gh_larson_order_enumeration_wellorder {A W Ω f : M.Domain}
    (rel : M.IsSetRelation J W) (p : GhLarsonOrderEnumeration Z A W Ω f) :
    M.IsSetCodedWellOrder J W A := by
  have ord := p.ordinal
  have ff := p.bijective
  refine ⟨⟨rel,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro a aa aw
    obtain ⟨i,_,ia⟩ := ff.2 a aa
    exact KP.mem_irrefl_d K i ((p.ordered i a i a ia ia).mp aw)
  · intro a aa b ab c ac abW bcW
    obtain ⟨i,_,ia⟩ := ff.2 a aa
    obtain ⟨j,_,jb⟩ := ff.2 b ab
    obtain ⟨k,kΩ,kc⟩ := ff.2 c ac
    exact (p.ordered i a k c ia kc).mpr ((ord.mem kΩ).transitive j
      ((p.ordered j b k c jb kc).mp bcW) i ((p.ordered i a j b ia jb).mp abW))
  · intro a aa b ab
    obtain ⟨i,iΩ,ia⟩ := ff.2 a aa
    obtain ⟨j,jΩ,jb⟩ := ff.2 b ab
    rcases ord.compare_eq_l Z.1 iΩ jΩ with eq|lt|gt
    · subst j
      exact .inl (ff.1.1.1.2 i a b ia jb ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((p.ordered i a j b ia jb).mpr lt))
    · exact .inr (.inr ((p.ordered j b i a jb ia).mpr gt))
  · intro X sub ne
    obtainₛ I,cert := ⟪i ∈ Ω | ∃ a ∈ X, rd_entry0_sat_l(i,a,f)⟫
    obtain ⟨a,aX⟩ := ne
    obtain ⟨i,iΩ,ia⟩ := ff.2 a (sub a aX)
    obtain ⟨j,jI,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cert i).mpr ⟨iΩ,a,aX,ia⟩⟩
    obtain ⟨jΩ,b,bX,jb⟩ := (cert j).mp jI
    refine ⟨b,bX,fun c cX => ?_⟩
    obtain ⟨k,kΩ,kc⟩ := ff.2 c (sub c cX)
    rcases ord.compare_eq_l Z.1 jΩ kΩ with eq|lt|gt
    · subst k
      exact .inl (ff.1.1.1.2 j b c jb kc ▸ fun _ => Iff.rfl)
    · exact .inr ((p.ordered j b k c jb kc).mpr lt)
    · exact (min k ((cert k).mpr ⟨kΩ,c,cX,kc⟩) gt).elim

include Z in
/-- The real wellorder graph encodes precisely the chosen bijection's
ordinal comparisons. Its carrier A is the old real set itself. -/
theorem gh_larson_encode_enumeration_as_wellorder {A Ω f : M.Domain}
    (ord : M.IsOrdinal Ω) (ff : M.IsSetBijectionFromTo J f Ω A) :
    ∃ W, M.IsSetRelationOn J W A ∧ M.IsSetCodedWellOrder J W A ∧
      GhLarsonOrderEnumeration Z A W Ω f ∧
      ∀ a b, Rd_entry_d a b W ↔ M.mem a A ∧ M.mem b A ∧
        ∃ i j, Rd_entry_d i a f ∧ Rd_entry_d j b f ∧ M.mem i j := by
  obtainₛ W,rel,read := ⟪a,b ∈ A |
    ∃ i j, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(j,b,f) ∧ i ∈ j⟫ using J
  have p : GhLarsonOrderEnumeration Z A W Ω f := by
    refine ⟨ord,ff,?_⟩
    intro i a j b ia jb
    constructor
    · intro ab
      obtain ⟨_,_,k,l,ka,lb,kl⟩ := (read a b).mp ab
      have ki := ff.1.2 k i a ka ia
      have lj := ff.1.2 l j b lb jb
      exact lj ▸ ki ▸ kl
    · intro ij
      exact (read a b).mpr ⟨ff.1.1.output_mem_of_pairMember ia,ff.1.1.output_mem_of_pairMember jb,
        i,j,ia,jb,ij⟩
  exact ⟨W,rel,gh_larson_order_enumeration_wellorder Z rel.1 p,p,read⟩

include Z in
private theorem larson_order_inverse_is_collapse {A W Ω f : M.Domain}
    (p : GhLarsonOrderEnumeration Z A W Ω f) :
    ∃ q, M.IsWellOrderCollapseFunction J q W A A ∧ M.IsRangeOf J Ω q ∧
      ∀ a i, Rd_entry_d a i q ↔ Rd_entry_d i a f := by
  obtain ⟨q,qb,read⟩ := ZF.exists_inverseBijectionWithPairs Z J p.bijective
  refine ⟨q,⟨qb.1.1.1,qb.1.1.2.1,Structure.IsRelationInitialSegment.refl J W A,?_⟩,?_,read⟩
  · intro a aa i ai j
    have ia := (read a i).mp ai
    constructor
    · intro ji
      have jΩ := p.ordinal.transitive i (qb.1.1.output_mem_of_pairMember ai) j ji
      obtain ⟨b,ba,jb⟩ := p.bijective.1.1.2.2 j jΩ
      exact ⟨b,ba,(p.ordered j b i a jb ia).mpr ji,(read b j).mpr jb⟩
    · rintro ⟨b,_,bw,bj⟩
      exact (p.ordered j b i a ((read b j).mp bj) ia).mp bw
  · intro i
    exact ⟨fun ii => let ⟨a,_,ai⟩ := qb.2 i ii; ⟨a,ai⟩,
      fun ⟨a,ai⟩ => qb.1.1.output_mem_of_pairMember ai⟩

include Z in
/-- The ordinal and the actual forward graph are uniquely determined
by the same carrier and relation. Repeated old collapse moves are
not part of this code. -/
theorem gh_larson_decode_order_enumeration_unique {A W Ω Ω' f f' : M.Domain}
    (well : M.IsSetCodedWellOrder J W A)
    (p : GhLarsonOrderEnumeration Z A W Ω f)
    (p' : GhLarsonOrderEnumeration Z A W Ω' f') : Ω=Ω' ∧ f=f' := by
  obtain ⟨q,c,r,read⟩ := larson_order_inverse_is_collapse Z p
  obtain ⟨q',c',r',read'⟩ := larson_order_inverse_is_collapse Z p'
  obtain ⟨δ,_,un⟩ := ZF.wellOrderType_existsUnique Z J well
  have e : Ω = Ω' := (un Ω ⟨q,c,r⟩).trans (un Ω' ⟨q',c',r'⟩).symm
  have eq := c.eq_of_collapseValue_unique Z J well c' (fun a aa i j hi hj => by
    obtain ⟨x,_,unique⟩ := ZF.wellOrderCollapseValue_existsUnique Z J well a aa
    exact (unique i hi).trans (unique j hj).symm)
  refine ⟨e,p.bijective.1.1.1.1.eq_of_pairMember_iff Z.1 p'.bijective.1.1.1.1 (fun i a => ?_)⟩
  exact (read a i).symm.trans (eq ▸ read' a i)

include Z in
/-- Decode the order in the model having A and W. The inverse is
the native wellorder collapse, not a function chosen outside it. -/
theorem gh_larson_decode_wellorder {A W : M.Domain} (well : M.IsSetCodedWellOrder J W A) :
    ∃ Ω f k, GhLarsonOrderEnumeration Z A W Ω f ∧ M.IsSetBijectionFromTo J k A Ω ∧
      (∀ a i, Rd_entry_d a i k ↔ Rd_entry_d i a f) ∧
      ∀ Ω' f', GhLarsonOrderEnumeration Z A W Ω' f' → Ω=Ω' ∧ f=f' := by
  obtain ⟨Ω,h,_⟩ := ZF.wellOrderType_existsUnique Z J well
  have ord := h.isOrdinal Z J well
  obtain ⟨k,c,r⟩ := h
  have kb : M.IsSetBijectionFromTo J k A Ω := by
    refine ⟨⟨⟨c.1,c.2.1,?_⟩,c.isSetInjective Z J well⟩,?_⟩
    · intro a aa
      obtain ⟨i,ai⟩ := (c.2.1 a).mp aa
      exact ⟨i,(r i).mpr ⟨a,ai⟩,ai⟩
    · intro i iΩ
      obtain ⟨a,ai⟩ := (r i).mp iΩ
      exact ⟨a,(c.2.1 a).mpr ⟨i,ai⟩,ai⟩
  obtain ⟨f,ff,back⟩ := ZF.exists_inverseBijectionWithPairs Z J kb
  have p : GhLarsonOrderEnumeration Z A W Ω f :=
    ⟨ord,ff,fun i a j b ia jb => c.relation_iff_mem Z J well ((back i a).mp ia) ((back j b).mp jb)⟩
  exact ⟨Ω,f,k,p,kb,fun a i => (back i a).symm,fun _ _ => gh_larson_decode_order_enumeration_unique Z well p⟩

include Z in
/-- The enumeration certificate transports through a genuine full map.
This compares actual internal graphs; no model is assumed externally
transitive or externally well-founded. -/
theorem gh_larson_order_enumeration_image
    {N : Structure.{v}} (V : N.Models ZF) (e : FullMap M N) {A W Ω f : M.Domain}
    (p : GhLarsonOrderEnumeration Z A W Ω f) :
    GhLarsonOrderEnumeration V (e.map A) (e.map W) (e.map Ω) (e.map f) := by
  have fi := image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair (ZF.modelsKP V))
    e.map e.inj e.full p.bijective.1
  have entry x y R := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 x y R
  refine ⟨image_ordinal_l e.map e.inj e.full Z.1
    (fun _ hx => KP.mem_minimal_exists_d (ZF.modelsKP V) hx) p.ordinal,⟨fi,?_⟩,?_⟩
  · intro y yy
    obtain ⟨a,aa,rfl⟩ := (e.full A y).mp yy
    obtain ⟨i,iΩ,ia⟩ := p.bijective.2 a aa
    exact ⟨e.map i,e.mem.mpr iΩ,(entry i a f).mp ia⟩
  · intro i a j b ia jb
    obtain ⟨i',_,rfl⟩ := (e.full Ω i).mp (fi.1.input_mem_of_pairMember ia)
    obtain ⟨a',_,rfl⟩ := (e.full A a).mp (fi.1.output_mem_of_pairMember ia)
    obtain ⟨j',_,rfl⟩ := (e.full Ω j).mp (fi.1.input_mem_of_pairMember jb)
    obtain ⟨b',_,rfl⟩ := (e.full A b).mp (fi.1.output_mem_of_pairMember jb)
    exact (entry a' b' W).symm.trans
      ((p.ordered i' a' j' b' ((entry i' a' f).mpr ia) ((entry j' b' f).mpr jb)).trans e.mem.symm)

/-- When the decoded order and its old real carrier agree in a common
model, both reconstructed ordinal indices and both enumeration
graphs agree as actual sets (not merely up to isomorphism). -/
theorem gh_larson_two_models_same_wellorder_decode
    {N : Structure.{v}} {Q : Structure.{t}}
    (V : N.Models ZF) (QZ : Q.Models ZF) (e : FullMap M Q) (d : FullMap N Q)
    {A W Ω f : M.Domain} {A' W' Ω' f' : N.Domain}
    (p : GhLarsonOrderEnumeration Z A W Ω f) (p' : GhLarsonOrderEnumeration V A' W' Ω' f')
    (sameA : e.map A = d.map A') (sameW : e.map W = d.map W')
    (well : Q.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP QZ)) (e.map W) (e.map A)) :
    e.map Ω = d.map Ω' ∧ e.map f = d.map f' := by
  have l := gh_larson_order_enumeration_image Z QZ e p
  have r := gh_larson_order_enumeration_image V QZ d p'
  exact gh_larson_decode_order_enumeration_unique QZ well l (sameA.symm ▸ sameW.symm ▸ r)

#print axioms gh_larson_encode_enumeration_as_wellorder
#print axioms gh_larson_decode_order_enumeration_unique
#print axioms gh_larson_decode_wellorder
#print axioms gh_larson_two_models_same_wellorder_decode
end UltimateL.Intro.RankMarker
