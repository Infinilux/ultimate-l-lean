import UltimateL_Woodin44NamedSupportReturn
import UltimateL_WoodinGHLarsonThinPowersets
import YesMetaZFC.SetTheory.Card.CountablePair

/-! Simultaneous descent of the *entire repertoire* of projected cone supports.
The original source nodes are ordinal-numbered in D, not in N. D-AD+DC
makes the distinct countably coded supports jointly countable. The exact
row repertoire, including empty rows, is coded by one original graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N D : Structure.{0}} (W : N.Models ZF) (Z : D.Models ZF) (e : FullMap N D)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate ConeWords / coneWords_m (w Q K₀ S a P) in D using Z,J :=
  ⟪∀ s, s ∈ P ↔ s ∈ S ∧ ConeSupport(w,Q,K₀,a,s)⟫

set_predicate ConeIndex / coneIndex_m (w Q K₀ S j P ξ) in D using Z,J :=
  ⟪∃ a ∈ K₀, rd_entry0_sat_l(a,ξ,j) ∧ ConeWords(w,Q,K₀,S,a,P)⟫

set_predicate FirstConeIndex / firstConeIndex_m (w Q K₀ S j P ξ) in D using Z,J :=
  ⟪ConeIndex(w,Q,K₀,S,j,P,ξ) ∧ ∀ η ∈ ξ, ¬ ConeIndex(w,Q,K₀,S,j,P,η)⟫

/-- The upper model can count the whole genuine repertoire. The only
numbering supplied is the original wellordering of source nodes. -/
theorem all_cone_words_countable {w R S γ K₀ j : D.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (ss : D.CardinalLessOrEqual J S w)
    (ord : D.IsOrdinal γ) (number : D.IsSetInjectionFromTo J j K₀ γ) (Q : D.Domain) :
    ∃ V, (∀ P, D.mem P V ↔ ∃ a, D.mem a K₀ ∧ ConeWords Z w Q K₀ S a P) ∧
      D.CardinalLessOrEqual J V w := by
  obtain ⟨powers,pow⟩ := ZF.exists_powerSet Z S
  obtainₛ V,read := ⟪P ∈ powers | ∃ a ∈ K₀, ConeWords(w,Q,K₀,S,a,P)⟫ using J
  have char P : D.mem P V ↔ ∃ a, D.mem a K₀ ∧ ConeWords Z w Q K₀ S a P :=
    (read P).trans ⟨And.right,fun ⟨a,ak,h⟩ => ⟨(pow P).mpr (fun s sp => ((h s).mp sp).1),a,ak,h⟩⟩
  have bound {P ξ} (hx : ConeIndex Z w Q K₀ S j P ξ) : D.mem ξ γ := by
    obtain ⟨a,_,ax,_⟩ := hx
    exact number.1.output_mem_of_pairMember ax
  obtainₛ (point) f,fn,fread := ⟪P ∈ V ↦ ξ ∈ γ | FirstConeIndex(w,Q,K₀,S,j,P,ξ)⟫ using J
  case value =>
    intro P pV
    obtain ⟨a,ak,hp⟩ := (char P).mp pV
    obtain ⟨ξ,xγ,ax⟩ := number.1.2.2 a ak
    obtainₛ X,readX := ⟪v ∈ γ | ConeIndex(w,Q,K₀,S,j,P,v)⟫ using J
    obtain ⟨v,vX,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨ξ,(readX ξ).mpr ⟨xγ,a,ak,ax,hp⟩⟩
    obtain ⟨vγ,vseen⟩ := (readX v).mp vX
    have least t (tv : D.mem t v) (ht : ConeIndex Z w Q K₀ S j P t) :=
      min t ((readX t).mpr ⟨bound ht,ht⟩) tv
    refine ⟨v,vγ,⟨vseen,least⟩,?_⟩
    intro t ht
    rcases ord.compare_eq_l Z.1 vγ (bound ht.1) with eq|lt|gt
    · exact eq
    · exact (ht.2 v lt vseen).elim
    · exact (least t gt ht.1).elim
  refine ⟨V,char,gh_larson_thin_power_countable Z real ss (fun p hp =>
    (pow p).mp ((read p).mp hp).1) ord ⟨f,fn,?_⟩ (fun _ _ o wi ri =>
      gh_larson_AD_wellorderable_real_codes_countable Z real ad dc o wi ri)⟩
  intro p q t pt qt
  obtain ⟨a,_,ai,pa⟩ := ((fread _ _).mp pt).2.1
  obtain ⟨b,_,bi,qb⟩ := ((fread _ _).mp qt).2.1
  obtain rfl := number.2 a b t ai bi
  exact Z.1.eq_of_same_members p q fun s => (pa s).trans (qb s).symm

/-- Return both the set of active indices and *all rows at once*,
rather than choosing an N-set separately for each outer node. -/
theorem section_all_cone_words_in_original {w R : N.Domain} (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (dc : Dc_d J (e.map w))
    {γ K₀ j : D.Domain} (ord : D.IsOrdinal γ) (number : D.IsSetInjectionFromTo J j K₀ γ) (Q : D.Domain) :
    ∃ S active table : N.Domain, Fseq_space_d I w w S ∧ N.MemberSubset active w ∧
      (∀ a, D.mem a K₀ → ∃ i, N.mem i active ∧ ∀ s, N.mem s S →
        (Rd_entry_d i s table ↔ ConeSupport Z (e.map w) Q K₀ a (e.map s))) ∧
      (∀ i, N.mem i active → ∃ a, D.mem a K₀ ∧ ∀ s, N.mem s S →
        (Rd_entry_d i s table ↔ ConeSupport Z (e.map w) Q K₀ a (e.map s))) := by
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  obtain ⟨S,fs,sc⟩ := ZF.fseq_countable_space_l I W real.1 ⟨id,bi⟩
  obtain ⟨h,hi⟩ := sc
  let S' := e.map S
  let w' := e.map w
  obtain ⟨V,char,num,ni⟩ := all_cone_words_countable Z upper ad dc
    ⟨e.map h,image_injection_l e.map e.inj e.full hi⟩ ord number Q
  obtainₛ A,ar := ⟪i ∈ w' | ∃ P ∈ V, rd_entry0_sat_l(P,i,num)⟫ using J
  obtain ⟨_,_,active,imA⟩ := gh_subset_of_countable_same_reals W Z e real upper
    (show N.CardinalLessOrEqual I w w from ⟨id,bi⟩) (fun i ia => ((ar i).mp ia).1)
  obtain ⟨box,prod⟩ := ZF.exists_cartesianProduct W I w S
  have ct := ZF.countable_product_l I W real.1 ⟨id,bi⟩ ⟨h,hi⟩ prod
  let box' := e.map box
  obtainₛ B,raw := ⟪z ∈ box' | ∃ i ∈ w', ∃ s ∈ S', kpair0_sat_l(z,i,s) ∧
    ∃ P ∈ V, rd_entry0_sat_l(P,i,num) ∧ s ∈ P⟫ using J
  have bs t (tb : D.mem t B) := ((raw t).mp tb).1
  have br i s : Rd_entry_d i s B ↔ D.mem i w' ∧ D.mem s S' ∧
      ∃ P, D.mem P V ∧ Rd_entry_d P i num ∧ D.mem s P := by
    constructor
    · rintro ⟨t,tip,tB⟩
      obtain ⟨_,k,kw,v,vs,tkv,rest⟩ := (raw t).mp tB
      obtain ⟨rfl,rfl⟩ := J.injective tip tkv
      exact ⟨kw,vs,rest⟩
    · rintro ⟨iw,ss,rest⟩
      obtain ⟨t,tip⟩ := J.total i s
      exact ⟨t,tip,(raw t).mpr ⟨(image_product_l e.map e.inj e.full prod t).mpr
        ⟨i,iw,s,ss,tip⟩,i,iw,s,ss,tip,rest⟩⟩
  obtain ⟨_,_,table,imB⟩ := gh_subset_of_countable_same_reals W Z e real upper ct bs
  have read (P i) (pi : Rd_entry_d P (e.map i) num) (pV : D.mem P V) (s) (ss : N.mem s S) :
      Rd_entry_d i s table ↔ D.mem (e.map s) P := by
    have et := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i s table
    rw [imB] at et
    exact et.trans ((br _ _).trans ⟨fun ⟨_,_,u,_,ui,su⟩ => ni.2 u P _ ui pi ▸ su,
      fun sp => ⟨ni.1.output_mem_of_pairMember pi,e.mem.mpr ss,P,pV,pi,sp⟩⟩)
  have act i : N.mem i active ↔ D.mem (e.map i) A := by rw [←imA]; exact e.mem.symm
  refine ⟨S,active,table,fs,fun i ia => e.mem.mp ((ar _).mp ((act i).mp ia)).1,?_,?_⟩
  · intro a ak
    obtainₛ P,pc := ⟪s ∈ S' | ConeSupport(w',Q,K₀,a,s)⟫ using J
    have pV := (char P).mpr ⟨a,ak,pc⟩
    obtain ⟨k,kw,pk⟩ := ni.1.2.2 P pV
    obtain ⟨i,iw,rfl⟩ := (e.full w k).mp kw
    refine ⟨i,(act i).mpr ((ar _).mpr ⟨e.mem.mpr iw,P,pV,pk⟩),fun s ss => ?_⟩
    exact (read P i pk pV s ss).trans ((pc _).trans ⟨And.right,fun t => ⟨e.mem.mpr ss,t⟩⟩)
  · intro i ia
    obtain ⟨_,P,pV,pi⟩ := (ar _).mp ((act i).mp ia)
    obtain ⟨a,ak,p⟩ := (char P).mp pV
    refine ⟨a,ak,fun s ss => ?_⟩
    exact (read P i pi pV s ss).trans ((p _).trans ⟨And.right,fun t => ⟨e.mem.mpr ss,t⟩⟩)

#print axioms all_cone_words_countable
#print axioms section_all_cone_words_in_original
end UltimateL.Intro.RankMarker