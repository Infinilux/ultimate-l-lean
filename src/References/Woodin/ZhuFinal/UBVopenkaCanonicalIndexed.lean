import UBVopenkaCanonicalSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

include Z in
theorem vp_relation_unique {L L' : M.Domain}
    (typed : ∀ p,M.mem p L → ∃ i j,KPair_d M p i j)
    (typed' : ∀ p,M.mem p L' → ∃ i j,KPair_d M p i j)
    (same : ∀ i j,Rd_entry_d i j L ↔ Rd_entry_d i j L') : L=L' := by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro h
    obtain ⟨i,j,ij⟩ := typed p h
    obtain ⟨q,qij,qh⟩ := (same i j).mp ⟨p,ij,h⟩
    exact kpair_unique_l M Z.1 qij ij ▸ qh
  · intro h
    obtain ⟨i,j,ij⟩ := typed' p h
    obtain ⟨q,qij,qh⟩ := (same i j).mpr ⟨p,ij,h⟩
    exact kpair_unique_l M Z.1 qij ij ▸ qh

theorem vp_raw_code_unique {A w C L z F T C' L' z' F' T' : M.Domain}
    (r : VpRawCode Z S A w C L z F T) (r' : VpRawCode Z S A w C' L' z' F' T') :
    C=C' ∧ L=L' ∧ z=z' ∧ F=F' ∧ T=T' := by
  obtain ⟨c,law,⟨O,o,bottom⟩,fam,name⟩ := r
  obtain ⟨c',law',⟨O',o',bottom'⟩,fam',name'⟩ := r'
  have eqC := Z.1.eq_of_same_members C C' fun q => (c q).trans (c' q).symm
  subst C'
  have eqL := vp_relation_unique Z law.2 law'.2 fun q r => (law.1 q r).trans (law'.1 q r).symm
  subst L'
  have eqO := Z.1.eq_of_same_members O O' fun q => ⟨fun h => (o q h).elim,fun h => (o' q h).elim⟩
  subst O'
  have eqz := vp_code_index_unique Z bottom bottom'
  subst z'
  have eqF := vp_exact_dense_unique Z S fam fam'
  have eqT := vp_relation_unique Z name.2 name'.2 fun q k => (name.1 q k).trans (name'.1 q k).symm
  exact ⟨rfl,rfl,rfl,eqF,eqT⟩

theorem vp_maps_unique {a b C L z F T f g l z' E U l' z'' E' U' : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C)
    (maps : VpIndexMaps a b C L z F T f g l z' E U)
    (maps' : VpIndexMaps a b C L z F T f g l' z'' E' U') :
    l=l' ∧ z'=z'' ∧ E=E' ∧ U=U' := by
  exact ⟨vp_relation_unique Z maps.2.2.2.2.1 maps'.2.2.2.2.1
    fun i j => (maps.2.1 i j).trans (maps'.2.1 i j).symm,
    ff.1.2 z' z'' z maps.1 maps'.1,
    vp_relation_unique Z maps.2.2.2.2.2.1 maps'.2.2.2.2.2.1
      fun i j => (maps.2.2.1 i j).trans (maps'.2.2.1 i j).symm,
    vp_relation_unique Z maps.2.2.2.2.2.2 maps'.2.2.2.2.2.2
      fun i j => (maps.2.2.2.1 i j).trans (maps'.2.2.2.1 i j).symm⟩

set_predicate VpCanonicalCode / vpCanonicalCode_m (S A w a b l z' E U) in M using Z,Z.1,J :=
  ⟪∃ C L z F T q r f g,VpRawCode(S,A,w,C,L,z,F,T) ∧
    VpCanonicalEnum(S,C,q,a,f) ∧ VpCanonicalEnum(S,F,r,b,g) ∧
    VpIndexMaps(a,b,C,L,z,F,T,f,g,l,z',E,U)⟫

theorem vp_canonical_code_unique {A w a b l z E U a' b' l' z' E' U' : M.Domain}
    (c : VpCanonicalCode Z S A w a b l z E U) (d : VpCanonicalCode Z S A w a' b' l' z' E' U') :
    a=a' ∧ b=b' ∧ l=l' ∧ z=z' ∧ E=E' ∧ U=U' := by
  obtain ⟨C,L,o,F,T,q,r,f,g,raw,ce,fe,maps⟩ := c
  obtain ⟨C',L',o',F',T',q',r',f',g',raw',ce',fe',maps'⟩ := d
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := vp_raw_code_unique Z S raw raw'
  obtain ⟨rfl,rfl,rfl⟩ := vp_canonical_enum_unique Z S ce ce'
  obtain ⟨rfl,rfl,rfl⟩ := vp_canonical_enum_unique Z S fe fe'
  obtain ⟨ll,zz,ee,uu⟩ := vp_maps_unique Z ce.1.2.1 maps maps'
  exact ⟨rfl,rfl,ll,zz,ee,uu⟩

theorem vp_raw_code_size {A w C L z F T κ μ : M.Domain}
    (strong : M.IsStrongLimitCardinal J κ) (small : M.mem μ κ)
    (asize : M.CardinalLessOrEqual J A μ) (raw : VpRawCode Z S A w C L z F T) :
    ∃ ν₀ ν₁,M.mem ν₀ κ ∧ M.mem ν₁ κ ∧
      M.CardinalLessOrEqual J C ν₀ ∧ M.CardinalLessOrEqual J F ν₁ := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z A
  obtain ⟨ν₀,hn₀,fp⟩ := ZF.strong_power_bound_l J Z strong small asize power
  obtain ⟨i,ic⟩ := vp_carrier_inj Z raw.1 power
  obtain ⟨j,jc⟩ := fp
  have csize := ZF.exists_compositionInjection Z J ic jc
  obtain ⟨Q,qp⟩ := ZF.exists_powerSet Z C
  obtain ⟨ν₁,hn₁,fq⟩ := ZF.strong_power_bound_l J Z strong hn₀ csize qp
  obtain ⟨g,gg⟩ := ZF.exists_inclusionInjection Z J (fun D dF =>
    (qp D).mpr (fun q qD => ((raw.2.2.2.1 D).mp dF).2.1 q qD |>.1))
  obtain ⟨k,kk⟩ := fq
  exact ⟨ν₀,ν₁,hn₀,hn₁,csize,ZF.exists_compositionInjection Z J gg kk⟩

/-- Canonical bounded ordinal-indexed actual generic code. This
conclusion uses only the local strong-limit bound and the original
fixed formula. It is not a statement of the strong game property. -/
theorem vp_canonical_code_bounded {A w R κ μ : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (od : Ob_d S A)
    (non : ∃ y,M.mem y A) (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (strong : M.IsStrongLimitCardinal J κ) (small : M.mem μ κ)
    (sz : M.CardinalLessOrEqual J A μ) :
    ∃ a b l z E U,VpCanonicalCode Z S A w a b l z E U ∧
      M.mem a κ ∧ M.mem b κ ∧ (∀ y,M.mem y A ↔ VpIndexOutput a b l z E U y) := by
  obtain ⟨C,L,o,F,T,raw,oz,_,hc,hl,ho,hf,ht,carrier,law,name,output⟩ :=
    vp_raw_code_exists Z S real sub od non ss φ closed pay
  obtain ⟨ν₀,ν₁,n₀,n₁,sizeC,sizeF⟩ := vp_raw_code_size Z S strong small sz raw
  obtain ⟨q,a,f,ce,ak⟩ := vp_canonical_enum_small Z S hc strong.1 n₀ sizeC
  obtain ⟨r,b,g,fe,bk⟩ := vp_canonical_enum_small Z S hf strong.1 n₁ sizeF
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K w w
  have bound p k (pk : Rd_entry_d p k T) : M.mem k P := by
    obtain ⟨n,m,pair,h⟩ := (name.1 p k).mp pk
    exact (prod k).mpr ⟨n,h.2.1,m,h.2.2.1,pair⟩
  obtain ⟨l,z,E,U,maps⟩ := vp_index_maps Z ce.1.2.1 fe.1.2.1 oz bound
  exact ⟨a,b,l,z,E,U,⟨C,L,o,F,T,q,r,f,g,raw,ce,fe,maps⟩,ak,bk,fun y =>
    (output y).trans (vp_index_output_equiv Z ce.1.2.1 fe.1.2.1 maps).symm⟩

#print axioms vp_canonical_code_unique
#print axioms vp_canonical_code_bounded
end UltimateL.HODSeat.RelativeDegree.Vopenka
