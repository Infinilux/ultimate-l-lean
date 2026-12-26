import UltimateL_WoodinGHSlidingCardinal
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_sliding_countable_indexed_union {w A F U κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (inf : M.IsInfiniteCardinal J w κ)
    (count : M.CardinalLessOrEqual J A w) (func : M.IsSetFunction J F)
    (small : ∀ i S, M.mem i A → M.PairMember J i S F → M.CardinalLessOrEqual J S κ)
    (read : ∀ x, M.mem x U ↔ ∃ i S, M.mem i A ∧ M.PairMember J i S F ∧ M.mem x S) :
    M.CardinalLessOrEqual J U κ := by
  obtain ⟨f, hf⟩ := count
  obtainₛ P, hP := ⟪U × κ⟫ using J
  obtainₛ B, hB := ⟪𝒫(P)⟫
  obtainₛ X, hX := ⟪w ∪ B⟫
  letₛ T := ⟪n, g ∈ X | ∀ i ∈ A, ∀ S,
    ⟨i, n⟩[_] ∈ f → ⟨i, S⟩[_] ∈ F → Formula.satisfies_isInjectionFromTo_iff(g,S,κ)⟫ using J with _rel, edge
  obtain ⟨G, hG, hGsel⟩ := dc_uniformize_l Z hw dc (X := B) (R := T) (by
    intro n hn
    have nx : M.mem n X := (hX n).mpr (.inl hn)
    by_cases h : ∃ i S, M.mem i A ∧ M.PairMember J i n f ∧ M.PairMember J i S F
    · obtain ⟨i,S,hi,hin,hiS⟩ := h
      obtain ⟨g,hg⟩ := small i S hi hiS
      have gb : M.mem g B := (hB g).mpr (by
        intro p hp
        obtain ⟨x,k,pcode⟩ := hg.1.1.1 p hp
        have xk : M.PairMember J x k g := ⟨p,pcode,hp⟩
        exact (hP p).mpr ⟨x,(read x).mpr ⟨i,S,hi,hiS,hg.1.input_mem_of_pairMember xk⟩,
          k,hg.1.output_mem_of_pairMember xk,pcode⟩)
      refine ⟨g,gb,(edge n g).mpr ⟨nx,(hX g).mpr (.inr gb),?_⟩⟩
      intro i' _ S' hi'n hi'S'
      have ii' := hf.2 i i' n hin hi'n
      subst i'
      have ss := func.2 i S S' hiS hi'S'
      simpa only [← ss] using hg
    · obtain ⟨e, empty⟩ := KP.exists_empty K
      have eb : M.mem e B := (hB e).mpr (fun x hx => (empty x hx).elim)
      exact ⟨e,eb,(edge n e).mpr ⟨nx,(hX e).mpr (.inr eb),fun i hi S iN iS => (h ⟨i,S,hi,iN,iS⟩).elim⟩⟩)
  have gsmall {n g i S} (ng : M.PairMember J n g G) (hi : M.mem i A)
      (hin : M.PairMember J i n f) (hiS : M.PairMember J i S F) :
      M.IsSetInjectionFromTo J g S κ :=
    ((edge n g).mp (hGsel n g ng)).2.2 i hi S hin hiS
  have gfn := fn0_function_l K hG
  have ord := hw.isOrdinal K
  letₛ W := ⟪w × κ⟫ using J with prod
  letₛ H := ⟪x ∈ U ↦ p ∈ W | ∃ n ∈ w, ∃ k, ∃ i ∈ A, ∃ S g,
      kpair0_sat_l(p,n,k) ∧ ⟨i,n⟩[_] ∈ f ∧ ⟨i,S⟩[_] ∈ F ∧ x ∈ S ∧
      ⟨n,g⟩[_] ∈ G ∧ ⟨x,k⟩[_] ∈ g ∧
      ∀ m ∈ n, ¬ ∃ j ∈ A, ∃ D, ⟨j,m⟩[_] ∈ f ∧ ⟨j,D⟩[_] ∈ F ∧ x ∈ D⟫ using J with injfn, hEdge
  case total =>
    intro x hx
    obtain ⟨i,S,hi,hiS,hxS⟩ := (read x).mp hx
    obtain ⟨n,hn,hin⟩ := hf.1.2.2 i hi
    letₛ C := ⟪m ∈ w | ∃ j ∈ A, ∃ D, ⟨j,m⟩[_] ∈ f ∧ ⟨j,D⟩[_] ∈ F ∧ x ∈ D⟫ with cRead
    obtain ⟨m,hm,least⟩ := ord.least_eq_l Z.1
      (fun j (hj : M.mem j C) => ((cRead j).mp hj).1)
      ⟨n,(cRead n).mpr ⟨hn,i,hi,S,hin,hiS,hxS⟩⟩
    obtain ⟨hmw,j,hj,D,hjm,hjD,hxD⟩ := (cRead m).mp hm
    obtain ⟨g,_,hmg⟩ := gfn.2.2 m hmw
    obtain ⟨k,_,hxk⟩ := (gsmall hmg hj hjm hjD).1.2.2 x hxD
    obtain ⟨p,hp⟩ := J.total m k
    refine ⟨p,m,hmw,k,j,hj,D,g,hp,hjm,hjD,hxD,hmg,hxk,?_⟩
    intro l hl ex
    have hlC := (cRead l).mpr ⟨ord.transitive m hmw l hl,ex⟩
    rcases least l hlC with eq | ml
    · exact KP.mem_irrefl_d K l (eq ▸ hl)
    · exact KP.mem_irrefl_d K m ((ord.mem hmw).transitive l hl m ml)
  case unique =>
    intro x _ p q
    rintro ⟨n,hn,k,i,hi,S,g,hp,hin,hiS,hxS,hng,hxk,hmin⟩
      ⟨m,hm,l,j,hj,D,e,hq,hjm,hjD,hxD,hme,hxl,hmin'⟩
    rcases ord.compare_eq_l Z.1 hn hm with eq | nm | mn
    · subst m
      have eq := gfn.1.2 n g e hng hme
      subst e
      have eq := (gsmall hng hi hin hiS).1.1.2 x k l hxk hxl
      subst l
      exact J.unique hp hq
    · exact (hmin' n nm ⟨i,hi,S,hin,hiS,hxS⟩).elim
    · exact (hmin m mn ⟨j,hj,D,hjm,hjD,hxD⟩).elim
  case bound =>
    intro x p _
    rintro ⟨n,hn,k,i,hi,S,g,hp,hin,hiS,_,hng,hxk,_⟩
    exact (prod p).mpr ⟨n,hn,k,(gsmall hng hi hin hiS).1.output_mem_of_pairMember hxk,hp⟩
  have hInj : M.IsSetInjectionFromTo J H U W := by
    refine ⟨injfn,?_⟩
    intro x y p hxp hyp
    obtain ⟨n,_,k,i,hi,S,g,hp,hin,hiS,_,hng,hxk,_⟩ := (hEdge x p).mp hxp |>.2
    obtain ⟨m,_,l,j,_,D,e,hq,hjm,_,_,hme,hyl,_⟩ := (hEdge y p).mp hyp |>.2
    obtain ⟨rfl,rfl⟩ := J.injective hp hq
    have eq := gfn.1.2 n g e hng hme
    subst e
    exact (gsmall hng hi hin hiS).2 x y k hxk hyl
  obtainₛ idK, hidK := ⟪idₛ(κ)⟫ using J
  obtain ⟨j,hj⟩ := ZF.infinite_product_l J Z hw inf inf.2 ⟨idK,hidK.1⟩ prod
  exact ZF.exists_compositionInjection Z J hInj hj


/-- Under DC an infinite successor cardinal cannot have cofinality ω.
Only countable choice for injections into κ and κ×κ ≃ κ are used. -/
theorem gh_sliding_not_hartogs {w κ ζ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (inf : M.IsInfiniteCardinal J w κ)
    (cf : M.IsCofinality J w ζ) (hart : M.IsHartogsNumber J ζ κ) : False := by
  obtain ⟨D,⟨_,sub,un⟩,small⟩ := (ZF.cf_omega_countable_l J Z hw).mp cf
  obtainₛ (point) F,idf,read := ⟪i ∈ D ↦ j ∈ D | i = j⟫ using J
  have id i a (h : M.PairMember J i a F) : i = a := by
    exact ((read i a).mp h).2
  have less : M.CardinalLessOrEqual J ζ κ := by
    apply gh_sliding_countable_indexed_union Z hw dc inf small idf.1
    · intro i S hi is
      obtain rfl := id i S is
      exact (hart.2 i (hart.1.mem (sub i hi))).mp (sub i hi)
    intro x
    refine (un x).trans ⟨fun ⟨i,hi,h⟩ => ⟨i,i,hi,(read i i).mpr ⟨hi,rfl⟩,h⟩,?_⟩
    rintro ⟨i,S,hi,is,h⟩
    obtain rfl := id i S is
    exact ⟨i,hi,h⟩
  exact KP.mem_irrefl_d K ζ ((hart.2 ζ hart.1).mpr less)

open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Pmax

theorem gh_sliding_hartogs_below {w κ ζ η : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (card : M.IsCardinal J ζ)
    (cf : M.IsCofinality J w ζ) (inf : M.IsInfiniteCardinal J w κ)
    (kz : M.mem κ ζ) (hart : M.IsHartogsNumber J η κ) : M.mem η ζ := by
  rcases KP.ordinal_trichotomy_l K hart.1 card.1 with rfl|lt|gt
  · exact (gh_sliding_not_hartogs Z hw dc inf cf hart).elim
  · exact lt
  exact (ZF.cardinal_not_le_member_l J Z card kz ((hart.2 ζ card.1).mp gt)).elim

theorem gh_sliding_hard_limit {w R f g x I E A S U β ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    M.IsCardinal J ζ ∧ ∀ κ, M.IsInfiniteCardinal J w κ → M.mem κ ζ →
      ∀ η, M.IsHartogsNumber J η κ → M.mem η ζ := by
  have card := gh_sliding_hard_cardinal Z real ad idx xr hard
  have cf := hard.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨card,fun _ inf kz _ h => gh_sliding_hartogs_below Z real.1 dc card cf inf kz h⟩

#print axioms gh_sliding_not_hartogs
#print axioms gh_sliding_hard_limit
end UltimateL.Intro.RankMarker
