import ColumnReadySmallTransitive
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSyntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- Add every unordered pair over a transitive wellorderably bounded
set. This is a small transitive envelope, not its whole powerset. -/
theorem small_pair_envelope {w κ X : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (xt : M.TransitiveSet X)
    (sz : M.CardinalLessOrEqual I X κ) :
    ∃ Y,M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ∧M.MemberSubset X Y∧
      ∀ a b p,M.mem a X→M.mem b X→Pair_d M p a b→M.mem p Y := by
  obtainₛ P,prod := ⟪X × X⟫ using I
  obtainₛ U,pow := ⟪𝒫(X)⟫
  obtainₛ D,read := ⟪p∈U | ∃a∈X,∃b∈X,pair0_sat_l(p,a,b)⟫
  obtainₛ (point) H,hf,law := ⟪p∈P ↦ s∈D | ∃a∈X,∃b∈X,kpair0_sat_l(p,a,b)∧pair0_sat_l(s,a,b)⟫ using I
  case value =>
    intro p pp
    obtain ⟨a,ax,b,bx,pair⟩ := (prod p).mp pp
    obtain ⟨d,dp⟩ := KP.exists_pair K a b
    have dU := (pow d).mpr (fun x xd=>(dp x).mp xd |>.elim (fun h=>h ▸ ax) (fun h=>h ▸ bx))
    refine ⟨d,(read d).mpr ⟨dU,a,ax,b,bx,dp⟩,⟨a,ax,b,bx,pair,dp⟩,?_⟩
    rintro s ⟨a',_,b',_,pair',sp⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact Z.1.eq_of_same_members _ _ (fun z=>(dp z).trans (sp z).symm)
  have onto : M.IsSetSurjectiveOnto I H P D := by
    intro d dd
    obtain ⟨_,a,ax,b,bx,dp⟩ := (read d).mp dd
    obtain ⟨p,pair⟩ := I.total a b
    have pp := (prod p).mpr ⟨a,ax,b,bx,pair⟩
    exact ⟨p,pp,(law p d).mpr ⟨pp,a,ax,b,bx,pair,dp⟩⟩
  have dsmall := ZF.ordinal_image_bound_l I Z inf.1.1
    (ZF.infinite_product_l I Z hw inf sz sz prod) hf onto
  obtainₛ Y,un := ⟪X ∪ D⟫
  refine ⟨Y,?_,ZF.infinite_union_two_l I Z hw inf sz dsmall un,
    fun a ax=>(un a).mpr (.inl ax),?_⟩
  · intro p py a ap
    rcases (un p).mp py with px|pd
    · exact (un a).mpr (.inl (xt p px a ap))
    · exact (un a).mpr (.inl ((pow p).mp ((read p).mp pd).1 a ap))
  · intro a b p ax bx pp
    exact (un p).mpr (.inr ((read p).mpr ⟨(pow p).mpr (fun x xp=>(pp x).mp xp |>.elim
      (fun h=>h ▸ ax) (fun h=>h ▸ bx)),a,ax,b,bx,pp⟩))

theorem small_kpair_envelope {w κ X : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (xt : M.TransitiveSet X)
    (sz : M.CardinalLessOrEqual I X κ) :
    ∃Y,M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ∧M.MemberSubset X Y∧
      ∀ a b p,M.mem a X→M.mem b X→KPair_d M p a b→M.mem p Y := by
  obtain ⟨A,aTr,asz,sub,pairs⟩ := small_pair_envelope Z hw inf xt sz
  obtain ⟨Y,yt,ysz,sub',pairs'⟩ := small_pair_envelope Z hw inf aTr asz
  refine ⟨Y,yt,ysz,fun x xx=>sub' x (sub x xx),?_⟩
  rintro a b p ax bx ⟨s,t,hs,ht,hp⟩
  have hs' : Pair_d M s a a := fun z=>(hs z).trans ⟨fun e=>.inl e,fun h=>h.elim id id⟩
  exact pairs' s t p (pairs a a s ax ax hs') (pairs a b t ax bx ht) hp

theorem small_family_envelope {w κ C D : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (ct : M.TransitiveSet C)
    (cs : M.CardinalLessOrEqual I C κ) (ds : M.CardinalLessOrEqual I D κ)
    (sub : ∀ a,M.mem a D→M.MemberSubset a C) :
    ∃E,M.TransitiveSet E∧M.CardinalLessOrEqual I E κ∧M.MemberSubset C E∧M.MemberSubset D E := by
  obtainₛ E,un := ⟪C ∪ D⟫
  refine ⟨E,?_,ZF.infinite_union_two_l I Z hw inf cs ds un,
    fun a ac=>(un a).mpr (.inl ac),fun a ad=>(un a).mpr (.inr ad)⟩
  intro a ae u ua
  exact (un u).mpr (.inl ((un a).mp ae |>.elim (fun ac=>ct a ac u ua) (fun ad=>sub a ad u ua)))

theorem small_single_envelope {w κ C a : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (ct : M.TransitiveSet C)
    (cs : M.CardinalLessOrEqual I C κ) (sub : M.MemberSubset a C) :
    ∃E,M.TransitiveSet E∧M.CardinalLessOrEqual I E κ∧M.MemberSubset C E∧M.mem a E := by
  obtain ⟨D,one⟩:=KP.exists_singleton K a
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨i,ii⟩:=inf.2
  obtain ⟨k,zk,_⟩:=ii.1.2.2 z zw
  obtain ⟨f,ff,law⟩:=ZF.exists_constantFunction Z I (source:=D) zk
  have ds:M.CardinalLessOrEqual I D κ := ⟨f,ff,fun u v k uv vk=>by
    exact (one u).mp (ff.input_mem_of_pairMember uv) |>.trans ((one v).mp (ff.input_mem_of_pairMember vk)).symm⟩
  obtain ⟨E,et,es,ce,de⟩:=small_family_envelope Z hw inf ct cs ds (fun y yd=>(one y).mp yd |>.symm ▸ sub)
  exact ⟨E,et,es,ce,de a ((one a).mpr rfl)⟩

#print axioms small_pair_envelope
#print axioms small_kpair_envelope
#print axioms small_single_envelope

end UltimateL.RouteCol
