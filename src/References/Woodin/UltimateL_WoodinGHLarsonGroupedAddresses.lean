import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Internal order types for the earliest-position grouping of an
already given family of enumerations. This file does not assert that a
relative constructible model supplies that family or its size bound. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The genuine predecessor collapse cannot have a value equal to δ
if every actual predecessor set injects into an ordinal below δ. -/
theorem gh_larson_order_type_le_of_small_predecessors
    {δ X Q : M.Domain} (card : M.IsCardinal J δ) (wo : M.IsSetCodedWellOrder J Q X)
    (small : ∀ a, M.mem a X → ∃ D γ,
      M.IsPredecessorSet J D Q X a ∧ M.mem γ δ ∧ M.CardinalLessOrEqual J D γ) :
    ∃ θ inv, M.IsOrdinal θ ∧ M.MemberSubset θ δ ∧ M.IsSetBijectionFromTo J inv θ X ∧
      ∀ i j x y, Rd_entry_d i x inv → Rd_entry_d j y inv → (Rd_entry_d x y Q ↔ M.mem i j) := by
  obtain ⟨θ,tp,_⟩ := ZF.wellOrderType_existsUnique Z J wo
  have ot := tp.isOrdinal Z J wo
  obtain ⟨F,fF,rr⟩ := tp
  have bj : M.IsSetBijectionFromTo J F X θ := by
    refine ⟨⟨⟨fF.1,fF.2.1,?_⟩,fF.isSetInjective Z J wo⟩,?_⟩
    · intro x xx
      obtain ⟨v,xv⟩ := (fF.2.1 x).mp xx
      exact ⟨v,(rr v).mpr ⟨x,xv⟩,xv⟩
    · intro v vv
      obtain ⟨x,xv⟩ := (rr v).mp vv
      exact ⟨x,(fF.2.1 x).mpr ⟨v,xv⟩,xv⟩
  obtain ⟨inv,bi,biRead⟩ := ZF.exists_inverseBijectionWithPairs Z J bj
  have no : ¬M.mem δ θ := by
    intro dθ
    obtain ⟨a,ax,da⟩ := bi.1.1.2.2 δ dθ
    obtain ⟨D,γ,pred,γd,le⟩ := small a ax
    obtainₛ (point) G,gf,gG := ⟪i ∈ δ ↦ b ∈ D | rd_entry0_sat_l(i,b,inv)⟫ using J
    case value =>
      intro i id
      obtain ⟨b,bx,ib⟩ := bi.1.1.2.2 i (ot.transitive δ dθ i id)
      have ba := (fF.relation_iff_mem Z J wo ((biRead i b).mp ib) ((biRead δ a).mp da)).mpr id
      exact ⟨b,(pred b).mpr ⟨bx,ba⟩,ib,fun _ => bi.1.1.1.2 i b _ ib⟩
    have inj : M.IsSetInjectionFromTo J G δ D :=
      ⟨gf,fun i j b ib jb => bi.1.2 i j b ((gG i b).mp ib).2 ((gG j b).mp jb).2⟩
    obtain ⟨H,hH⟩ := le
    exact (ZF.cardinal_not_le_member_l J Z card γd) (ZF.exists_compositionInjection Z J inj hH)
  have sub : M.MemberSubset θ δ := by
    rcases KP.ordinal_trichotomy_l K ot card.1 with eq|lt|gt
    · exact fun i it => eq ▸ it
    · exact card.1.transitive.memberSubset lt
    · exact (no gt).elim
  exact ⟨θ,inv,ot,sub,bi,fun i j x y ix jy =>
    fF.relation_iff_mem Z J wo ((biRead i x).mp ix) ((biRead j y).mp jy)⟩

set_predicate GhLarsonGroupedLess / ghLarsonGroupedLess_m (F R a b) in M :=
  ⟪∃ i j, rd_entry0_sat_l(a,i,F) ∧ rd_entry0_sat_l(b,j,F) ∧
    (i ∈ j ∨ (i = j ∧ rd_entry0_sat_l(a,b,R)))⟫

/-- Take the least occupied ordinal position of a subset, then its
syntax-least point in that fibre. This proves internal well-ordering,
whether or not the ambient model can externally enumerate X. -/
theorem gh_larson_grouped_well_order_on {δ X F R : M.Domain}
    (ord : M.IsOrdinal δ) (ff : M.IsSetFunctionFromTo J F X δ)
    (syntaxWO : M.IsSetCodedWellOrder J R X) :
    ∃ Q, M.IsSetRelationOn J Q X ∧ M.IsSetCodedWellOrder J Q X ∧ ∀ a b i j,
      Rd_entry_d a i F → Rd_entry_d b j F →
        (Rd_entry_d a b Q ↔ M.mem i j ∨ (i=j ∧ Rd_entry_d a b R)) := by
  let φ : BinarySchema 2 :=
    ⟨closedₛ ghLarsonGroupedLess_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push R
  have sat a b : φ.denote ρ a b ↔ GhLarsonGroupedLess F R a b := by
    simp only [φ,schema_eval,ghLarsonGroupedLess_sat_l Z.1]
    rfl
  obtain ⟨Q,qOn,qQ⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ X
  have qRead a b : Rd_entry_d a b Q ↔ M.mem a X ∧ M.mem b X ∧ GhLarsonGroupedLess F R a b :=
    (qQ a b).trans (and_congr_right fun _ => and_congr_right fun _ => sat a b)
  have law {a b i j} (ai : Rd_entry_d a i F) (bj : Rd_entry_d b j F) :
      Rd_entry_d a b Q ↔ M.mem i j ∨ (i=j ∧ Rd_entry_d a b R) := by
    refine (qRead a b).trans ⟨?_,?_⟩
    · rintro ⟨_,_,k,l,ak,bl,kl⟩
      obtain rfl := ff.1.2 a i k ai ak
      obtain rfl := ff.1.2 b j l bj bl
      exact kl.elim .inl (fun ⟨eq,ab⟩ => .inr ⟨Z.1.eq_of_same_members i j eq,ab⟩)
    · intro ij
      refine ⟨ff.input_mem_of_pairMember ai,ff.input_mem_of_pairMember bj,i,j,ai,bj,?_⟩
      rcases ij with lt|⟨eq,ab⟩
      · exact .inl lt
      · exact .inr ⟨fun x => by rw [eq],ab⟩
  refine ⟨Q,qOn,⟨⟨qOn.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩,fun _ _ _ _ => law⟩
  · intro a ax aa
    obtain ⟨i,iδ,ai⟩ := ff.2.2 a ax
    rcases (law ai ai).mp aa with bad|⟨_,bad⟩
    · exact KP.mem_irrefl_d K i bad
    · exact syntaxWO.linear.2.1.1 a ax bad
  · intro a ax b bx c cx ab bc
    obtain ⟨i,iδ,ai⟩ := ff.2.2 a ax
    obtain ⟨j,jδ,bj⟩ := ff.2.2 b bx
    obtain ⟨k,kδ,ck⟩ := ff.2.2 c cx
    apply (law ai ck).mpr
    rcases (law ai bj).mp ab with ij|⟨e,ab'⟩ <;>
      rcases (law bj ck).mp bc with jk|⟨f,bc'⟩
    · exact .inl ((ord.mem kδ).transitive j jk i ij)
    · exact .inl (f ▸ ij)
    · exact .inl (e.symm ▸ jk)
    · exact .inr ⟨e.trans f,syntaxWO.linear.2.1.2 a ax b bx c cx ab' bc'⟩
  · intro a ax b bx
    obtain ⟨i,iδ,ai⟩ := ff.2.2 a ax
    obtain ⟨j,jδ,bj⟩ := ff.2.2 b bx
    rcases ord.compare_eq_l Z.1 iδ jδ with eq|ij|ji
    · rcases syntaxWO.linear.2.2 a ax b bx with same|ab|ba
      · exact .inl same
      · exact .inr (.inl ((law ai bj).mpr (.inr ⟨eq,ab⟩)))
      · exact .inr (.inr ((law bj ai).mpr (.inr ⟨eq.symm,ba⟩)))
    · exact .inr (.inl ((law ai bj).mpr (.inl ij)))
    · exact .inr (.inr ((law bj ai).mpr (.inl ji)))
  · rintro Y yX ⟨a,ay⟩
    obtain ⟨i,iδ,ai⟩ := ff.2.2 a (yX a ay)
    obtainₛ D,dD := ⟪j ∈ δ | ∃ x ∈ Y, rd_entry0_sat_l(x,j,F)⟫
    obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨i,(dD i).mpr ⟨iδ,a,ay,ai⟩⟩
    obtain ⟨jδ,c,cy,cj⟩ := (dD j).mp jD
    obtainₛ B,bB := ⟪x ∈ Y | rd_entry0_sat_l(x,j,F)⟫
    obtain ⟨b,bb,syntaxLeast⟩ := syntaxWO.least B
      (fun x xb => yX x ((bB x).mp xb).1) ⟨c,(bB c).mpr ⟨cy,cj⟩⟩
    obtain ⟨by',bj⟩ := (bB b).mp bb
    refine ⟨b,by',?_⟩
    intro x xy
    obtain ⟨k,kδ,xk⟩ := ff.2.2 x (yX x xy)
    rcases ord.compare_eq_l Z.1 jδ kδ with eq|jk|kj
    · rcases syntaxLeast x ((bB x).mpr ⟨xy,eq.symm ▸ xk⟩) with same|bx
      · exact .inl same
      · exact .inr ((law bj xk).mpr (.inr ⟨eq,bx⟩))
    · exact .inr ((law bj xk).mpr (.inl jk))
    · exact (min k ((dD k).mpr ⟨kδ,x,xy,xk⟩) kj).elim

theorem gh_larson_grouped_well_order {δ X F R : M.Domain}
    (ord : M.IsOrdinal δ) (ff : M.IsSetFunctionFromTo J F X δ)
    (syntaxWO : M.IsSetCodedWellOrder J R X) :
    ∃ Q, M.IsSetCodedWellOrder J Q X ∧ ∀ a b i j,
      Rd_entry_d a i F → Rd_entry_d b j F →
        (Rd_entry_d a b Q ↔ M.mem i j ∨ (i=j ∧ Rd_entry_d a b R)) := by
  obtain ⟨Q,_,wo,read⟩ := gh_larson_grouped_well_order_on Z ord ff syntaxWO
  exact ⟨Q,wo,read⟩

set_predicate GhLarsonEnumerationHits / ghLarsonEnumerationHits_m (Es x i) in M :=
  ⟪∃ e ∈ Es, rd_entry0_sat_l(i,x,e)⟫

set_predicate GhLarsonFirstPosition / ghLarsonFirstPosition_m (Es δ x i) in M :=
  ⟪i ∈ δ ∧ GhLarsonEnumerationHits(Es,x,i) ∧
    ∀ j ∈ i, ¬ GhLarsonEnumerationHits(Es,x,j)⟫

/-- Es is a previously given actual set of enumeration graphs. For
the address proof it suffices that the graphs are functions and that
every element of X appears somewhere below δ. -/
structure GhLarsonEnumerationFamily (Es X δ : M.Domain) : Prop where
  function : ∀ e, M.mem e Es → M.IsSetFunction J e
  covers : ∀ x, M.mem x X → ∃ i, M.mem i δ ∧ GhLarsonEnumerationHits Es x i

include Z in
private theorem larson_minimal_unique {δ i j : M.Domain} (ord : M.IsOrdinal δ) (P : M.Domain → Prop)
    (hi : M.mem i δ ∧ P i ∧ ∀ k, M.mem k i → ¬ P k)
    (hj : M.mem j δ ∧ P j ∧ ∀ k, M.mem k j → ¬ P k) : i=j := by
  rcases ord.compare_eq_l Z.1 hi.1 hj.1 with eq|ij|ji
  · exact eq
  · exact (hj.2.2 i ij hi.2.1).elim
  · exact (hi.2.2 j ji hj.2.1).elim

theorem gh_larson_first_position_exists {δ X Es : M.Domain}
    (ord : M.IsOrdinal δ) (family : GhLarsonEnumerationFamily Z Es X δ) :
    ∃ F, M.IsSetFunctionFromTo J F X δ ∧
      ∀ x i, Rd_entry_d x i F ↔ M.mem x X ∧ GhLarsonFirstPosition Es δ x i := by
  obtainₛ (point) F,ff,read := ⟪x ∈ X ↦ i ∈ δ | GhLarsonFirstPosition(Es,δ,x,i)⟫ using J
  case value =>
    intro x xx
    obtainₛ D,dD := ⟪i ∈ δ | GhLarsonEnumerationHits(Es,x,i)⟫
    obtain ⟨i,iδ,hit⟩ := family.covers x xx
    obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨i,(dD i).mpr ⟨iδ,hit⟩⟩
    obtain ⟨jδ,jhit⟩ := (dD j).mp jD
    have first : GhLarsonFirstPosition Es δ x j :=
      ⟨jδ,jhit,fun k kj kh => min k ((dD k).mpr ⟨ord.transitive j jδ k kj,kh⟩) kj⟩
    exact ⟨j,jδ,first,fun _ h => larson_minimal_unique Z ord (GhLarsonEnumerationHits Es x) first h⟩
  exact ⟨F,ff,read⟩

set_predicate GhLarsonIndexedEnumerationHits / ghLarsonIndexedEnumerationHits_m (Es A x i c) in M :=
  ⟪∃ e ∈ Es, rd_entry0_sat_l(e,c,A) ∧ rd_entry0_sat_l(i,x,e)⟫

set_predicate GhLarsonFirstEnumeration / ghLarsonFirstEnumeration_m (Es A γ x i c) in M :=
  ⟪c ∈ γ ∧ GhLarsonIndexedEnumerationHits(Es,A,x,i,c) ∧
    ∀ d ∈ c, ¬ GhLarsonIndexedEnumerationHits(Es,A,x,i,d)⟫

set_predicate GhLarsonPrefixAddress / ghLarsonPrefixAddress_m (Es A F γ x t) in M :=
  ⟪∃ i c, rd_entry0_sat_l(x,i,F) ∧ GhLarsonFirstEnumeration(Es,A,γ,x,i,c) ∧ kpair0_sat_l(t,i,c)⟫

def GhLarsonGroupedPrefix (X F l D : M.Domain) : Prop :=
  ∀ x, M.mem x D ↔ M.mem x X ∧ ∃ i, M.mem i l ∧ Rd_entry_d x i F

set_option maxHeartbeats 1400000 in
/-- Before an ordinal l below δ the points inject into l×γ, where γ
indexes the actual small family of enumerations. The second coordinate
is the first enumeration that hits the point at its first position. -/
theorem gh_larson_grouped_prefix_small {w δ X Es F A γ l : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal δ) (wd : M.mem w δ)
    (family : GhLarsonEnumerationFamily Z Es X δ)
    (ff : M.IsSetFunctionFromTo J F X δ)
    (fRead : ∀ x i, Rd_entry_d x i F ↔ M.mem x X ∧ GhLarsonFirstPosition Es δ x i)
    (ai : M.IsSetInjectionFromTo J A Es γ) (γd : M.mem γ δ) (ld : M.mem l δ) :
    ∃ D ν, M.mem ν δ ∧ GhLarsonGroupedPrefix X F l D ∧ M.CardinalLessOrEqual J D ν := by
  obtainₛ D,dD := ⟪x ∈ X | ∃ i ∈ l, rd_entry0_sat_l(x,i,F)⟫
  obtainₛ P,pP := ⟪l × γ⟫ using J
  have γord := ord.mem γd
  obtainₛ (point) H,hf,hH := ⟪x ∈ D ↦ t ∈ P | GhLarsonPrefixAddress(Es,A,F,γ,x,t)⟫ using J
  case value =>
    intro x xd
    obtain ⟨_,i,il,xi⟩ := (dD x).mp xd
    obtain ⟨e,eE,ex⟩ := ((fRead x i).mp xi).2.2.1
    obtain ⟨c,cγ,ec⟩ := ai.1.2.2 e eE
    obtainₛ C,cC := ⟪k ∈ γ | GhLarsonIndexedEnumerationHits(Es,A,x,i,k)⟫
    obtain ⟨k,kC,min⟩ := KP.mem_minimal_exists_d K ⟨c,(cC c).mpr ⟨cγ,e,eE,ec,ex⟩⟩
    obtain ⟨kγ,kh⟩ := (cC k).mp kC
    have kw : GhLarsonFirstEnumeration Es A γ x i k :=
      ⟨kγ,kh,fun d dk dh => min d ((cC d).mpr ⟨γord.transitive k kγ d dk,dh⟩) dk⟩
    obtain ⟨t,tt⟩ := J.total i k
    refine ⟨t,(pP t).mpr ⟨i,il,k,kγ,tt⟩,⟨i,k,xi,kw,tt⟩,?_⟩
    rintro t' ⟨i',k',xi',kw',tt'⟩
    have eqi := ff.1.2 x i i' xi xi'
    subst i'
    have eqk := larson_minimal_unique Z γord (GhLarsonIndexedEnumerationHits Es A x i) kw kw'
    subst k'
    exact J.unique tt tt'
  have inj : M.IsSetInjectionFromTo J H D P := by
    refine ⟨hf,?_⟩
    intro x y t xt yt
    obtain ⟨_,i,k,xi,kw,xt'⟩ := (hH x t).mp xt
    obtain ⟨_,i',k',yi,yw,yt'⟩ := (hH y t).mp yt
    obtain ⟨e₁,e₂⟩ := J.injective xt' yt'
    subst i'
    subst k'
    obtain ⟨e,eE,ek,ex⟩ := kw.2.1
    obtain ⟨g,gE,gk,gy⟩ := yw.2.1
    have eq := ai.2 e g k ek gk
    subst g
    exact (family.function e eE).2 i x y ex gy
  obtain ⟨ν,νd,inf,lν,γν⟩ := ZF.common_cardinal_l J Z ord wd ld γd
  obtain ⟨G,gG⟩ := ZF.infinite_product_l J Z hw inf lν γν pP
  exact ⟨D,ν,νd,dD,ZF.exists_compositionInjection Z J inj gG⟩

structure GhLarsonAddressData (δ X Es R F Q θ inv : M.Domain) : Prop where
  positionFn : M.IsSetFunctionFromTo J F X δ
  positionRead : ∀ x i, Rd_entry_d x i F ↔ M.mem x X ∧ GhLarsonFirstPosition Es δ x i
  groupOn : M.IsSetRelationOn J Q X
  groupWell : M.IsSetCodedWellOrder J Q X
  groupRead : ∀ a b i j, Rd_entry_d a i F → Rd_entry_d b j F →
    (Rd_entry_d a b Q ↔ M.mem i j ∨ (i=j ∧ Rd_entry_d a b R))
  ordinal : M.IsOrdinal θ
  bound : M.MemberSubset θ δ
  inverse : M.IsSetBijectionFromTo J inv θ X
  inverseRead : ∀ i j x y, Rd_entry_d i x inv → Rd_entry_d j y inv →
    (Rd_entry_d x y Q ↔ M.mem i j)

/-- The canonical addresses of the earliest-position order fit in δ.
In the intended application δ is the local regular ω₂. The global
small family of enumerations gives a uniform bound, so only the
uncountable cardinal property of δ is used by this step. -/
theorem gh_larson_canonical_address_data {w δ X Es R : M.Domain}
    (hw : M.IsOmega w) (card : M.IsCardinal J δ) (wd : M.mem w δ)
    (syntaxWO : M.IsSetCodedWellOrder J R X) (family : GhLarsonEnumerationFamily Z Es X δ)
    (smallFamily : ∃ γ, M.mem γ δ ∧ M.CardinalLessOrEqual J Es γ) :
    ∃ F Q θ inv, GhLarsonAddressData Z δ X Es R F Q θ inv := by
  obtain ⟨γ,γd,A,ai⟩ := smallFamily
  obtain ⟨F,ff,fRead⟩ := gh_larson_first_position_exists Z card.1 family
  obtain ⟨Q,qOn,qwo,qRead⟩ := gh_larson_grouped_well_order_on Z card.1 ff syntaxWO
  have inf : M.IsInfiniteCardinal J w δ :=
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset wd)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  have pre a (ax : M.mem a X) : ∃ D ν, M.IsPredecessorSet J D Q X a ∧
      M.mem ν δ ∧ M.CardinalLessOrEqual J D ν := by
    obtain ⟨i,iδ,ai'⟩ := ff.2.2 a ax
    obtain ⟨l,lδ,il⟩ := lim.2.2 i iδ
    obtain ⟨C,ν,νd,cC,G,gG⟩ := gh_larson_grouped_prefix_small Z hw card.1 wd family ff fRead ai γd lδ
    obtainₛ D,dD := ⟪b ∈ X | rd_entry0_sat_l(b,a,Q)⟫
    have dC : M.MemberSubset D C := by
      intro b bd
      obtain ⟨bx,ba⟩ := (dD b).mp bd
      obtain ⟨j,_,bj⟩ := ff.2.2 b bx
      have jl : M.mem j l := ((qRead b a j i bj ai').mp ba).elim
        (fun ji => (card.1.mem lδ).transitive i il j ji) (fun eq => eq.1.symm ▸ il)
      exact (cC b).mpr ⟨bx,j,jl,bj⟩
    obtain ⟨J₀,jj⟩ := ZF.exists_inclusionInjection Z J dC
    exact ⟨D,ν,dD,νd,ZF.exists_compositionInjection Z J jj gG⟩
  obtain ⟨θ,inv,ot,sub,bij,last⟩ := gh_larson_order_type_le_of_small_predecessors Z card qwo pre
  exact ⟨F,Q,θ,inv,ff,fRead,qOn,qwo,qRead,ot,sub,bij,last⟩

theorem gh_larson_canonical_addresses {w δ X Es R : M.Domain}
    (hw : M.IsOmega w) (card : M.IsCardinal J δ) (wd : M.mem w δ)
    (syntaxWO : M.IsSetCodedWellOrder J R X) (family : GhLarsonEnumerationFamily Z Es X δ)
    (smallFamily : ∃ γ, M.mem γ δ ∧ M.CardinalLessOrEqual J Es γ) :
    ∃ F Q θ inv, M.IsSetFunctionFromTo J F X δ ∧
      (∀ x i, Rd_entry_d x i F ↔ M.mem x X ∧ GhLarsonFirstPosition Es δ x i) ∧
      M.IsSetCodedWellOrder J Q X ∧
      (∀ a b i j, Rd_entry_d a i F → Rd_entry_d b j F →
        (Rd_entry_d a b Q ↔ M.mem i j ∨ (i=j ∧ Rd_entry_d a b R))) ∧
      M.IsOrdinal θ ∧ M.MemberSubset θ δ ∧ M.IsSetBijectionFromTo J inv θ X ∧
      ∀ i j x y, Rd_entry_d i x inv → Rd_entry_d j y inv → (Rd_entry_d x y Q ↔ M.mem i j) := by
  obtain ⟨F,Q,θ,inv,d⟩ := gh_larson_canonical_address_data Z hw card wd syntaxWO family smallFamily
  exact ⟨F,Q,θ,inv,d.positionFn,d.positionRead,d.groupWell,d.groupRead,d.ordinal,d.bound,d.inverse,d.inverseRead⟩

/-- An order-preserving ordinal enumeration encodes the inverse of
the model's genuine collapse map, not merely some equinumerosity. -/
theorem gh_larson_order_enumeration_collapse {X Q θ inv : M.Domain}
    (ord : M.IsOrdinal θ) (bi : M.IsSetBijectionFromTo J inv θ X)
    (read : ∀ i j x y, Rd_entry_d i x inv → Rd_entry_d j y inv →
      (Rd_entry_d x y Q ↔ M.mem i j)) :
    ∃ F, M.IsWellOrderCollapseFunction J F Q X X ∧ M.IsRangeOf J θ F ∧
      ∀ i x, Rd_entry_d i x inv ↔ Rd_entry_d x i F := by
  obtain ⟨F,fb,fr⟩ := ZF.exists_inverseBijectionWithPairs Z J bi
  refine ⟨F,⟨fb.1.1.1,fb.1.1.2.1,Structure.IsRelationInitialSegment.refl J Q X,?_⟩,
    ?_,fun i x => (fr x i).symm⟩
  · intro x _ v xv m
    constructor
    · intro mv
      have vθ := fb.1.1.output_mem_of_pairMember xv
      obtain ⟨p,px,mp⟩ := bi.1.1.2.2 m (ord.transitive v vθ m mv)
      exact ⟨p,px,(read m v p x mp ((fr x v).mp xv)).mpr mv,(fr p m).mpr mp⟩
    · rintro ⟨p,_,px,pm⟩
      exact (read m v p x ((fr p m).mp pm) ((fr x v).mp xv)).mp px
  · intro v
    exact ⟨fun vθ => by obtain ⟨x,_,xv⟩ := fb.2 v vθ; exact ⟨x,xv⟩,
      fun ⟨_,xv⟩ => fb.1.1.output_mem_of_pairMember xv⟩

/-- For a fixed actual grouped well-order, both the ordinal and the
order-preserving address graph are independent of any witness used
to prove that the order is small. -/
theorem gh_larson_order_enumeration_unique {X Q θ θ' inv inv' : M.Domain}
    (wo : M.IsSetCodedWellOrder J Q X) (ord : M.IsOrdinal θ) (ord' : M.IsOrdinal θ')
    (bi : M.IsSetBijectionFromTo J inv θ X) (bi' : M.IsSetBijectionFromTo J inv' θ' X)
    (read : ∀ i j x y, Rd_entry_d i x inv → Rd_entry_d j y inv →
      (Rd_entry_d x y Q ↔ M.mem i j))
    (read' : ∀ i j x y, Rd_entry_d i x inv' → Rd_entry_d j y inv' →
      (Rd_entry_d x y Q ↔ M.mem i j)) :
    θ=θ' ∧ inv=inv' := by
  obtain ⟨F,fF,fRange,reverse⟩ := gh_larson_order_enumeration_collapse Z ord bi read
  obtain ⟨G,gG,gRange,reverse'⟩ := gh_larson_order_enumeration_collapse Z ord' bi' read'
  have eq : F=G := fF.eq_of_collapseValue_unique Z J wo gG (fun x xx a b ax bx => by
    obtain ⟨_,_,un⟩ := ZF.wellOrderCollapseValue_existsUnique Z J wo x xx
    exact (un a ax).trans (un b bx).symm)
  subst G
  exact ⟨Z.1.eq_of_same_members θ θ' (fun i => (fRange i).trans (gRange i).symm),
    bi.1.1.1.1.eq_of_pairMember_iff Z.1 bi'.1.1.1.1 (fun i x => (reverse i x).trans (reverse' i x).symm)⟩

/-- The address data are independent of the injection used in the
size proof. In particular the order and its enumeration are fixed by
the given family of enumerations and syntax well-order. -/
theorem gh_larson_canonical_address_data_unique {δ X Es R F Q θ inv F' Q' θ' inv' : M.Domain}
    (a : GhLarsonAddressData Z δ X Es R F Q θ inv)
    (b : GhLarsonAddressData Z δ X Es R F' Q' θ' inv') :
    F=F' ∧ Q=Q' ∧ θ=θ' ∧ inv=inv' := by
  have sameF := a.positionFn.1.1.eq_of_pairMember_iff Z.1 b.positionFn.1.1
    (fun x i => (a.positionRead x i).trans (b.positionRead x i).symm)
  subst F'
  have transfer {Qa Qb ta tb ia ib} (u : GhLarsonAddressData Z δ X Es R F Qa ta ia)
      (v : GhLarsonAddressData Z δ X Es R F Qb tb ib) {x y}
      (xy : Rd_entry_d x y Qa) : Rd_entry_d x y Qb := by
    obtain ⟨xx,yx⟩ := u.groupOn.2 x y xy
    obtain ⟨i,_,xi⟩ := u.positionFn.2.2 x xx
    obtain ⟨j,_,yj⟩ := u.positionFn.2.2 y yx
    exact (v.groupRead x y i j xi yj).mpr ((u.groupRead x y i j xi yj).mp xy)
  have sameQ := a.groupOn.1.eq_of_pairMember_iff Z.1 b.groupOn.1
    (fun _ _ => ⟨transfer a b,transfer b a⟩)
  subst Q'
  exact ⟨rfl,rfl,gh_larson_order_enumeration_unique Z a.groupWell a.ordinal b.ordinal
    a.inverse b.inverse a.inverseRead b.inverseRead⟩

#print axioms gh_larson_order_type_le_of_small_predecessors
#print axioms gh_larson_grouped_well_order_on
#print axioms gh_larson_grouped_well_order
#print axioms gh_larson_first_position_exists
#print axioms gh_larson_grouped_prefix_small
#print axioms gh_larson_canonical_address_data
#print axioms gh_larson_canonical_addresses
#print axioms gh_larson_order_enumeration_collapse
#print axioms gh_larson_order_enumeration_unique
#print axioms gh_larson_canonical_address_data_unique
end UltimateL.Intro.RankMarker
