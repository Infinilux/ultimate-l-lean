import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

/-! The internal countable-index and rank steps for the countable-section
argument of Jackson, Determinacy II, Theorem 2.14.

These steps use internal DC, not object-level AC. The AD obstruction to an
uncountable set of reals carrying the resulting rank is not proved here. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_dc_countable_indexed_union {w A F U : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (count : M.CardinalLessOrEqual J A w) (func : M.IsSetFunction J F)
    (small : ∀ i S, M.mem i A → M.PairMember J i S F → M.CardinalLessOrEqual J S w)
    (read : ∀ x, M.mem x U ↔ ∃ i S, M.mem i A ∧ M.PairMember J i S F ∧ M.mem x S) :
    M.CardinalLessOrEqual J U w := by
  obtain ⟨f, hf⟩ := count
  obtainₛ P, hP := ⟪U × w⟫ using J
  obtainₛ B, hB := ⟪𝒫(P)⟫
  obtainₛ X, hX := ⟪w ∪ B⟫
  letₛ T := ⟪n, g ∈ X | ∀ i ∈ A, ∀ S,
    ⟨i, n⟩[_] ∈ f → ⟨i, S⟩[_] ∈ F → Formula.satisfies_isInjectionFromTo_iff(g,S,w)⟫ using J with _rel, edge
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
      M.IsSetInjectionFromTo J g S w :=
    ((edge n g).mp (hGsel n g ng)).2.2 i hi S hin hiS
  have gfn := fn0_function_l K hG
  have ord := hw.isOrdinal K
  letₛ W := ⟪w × w⟫ using J with prod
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
  obtainₛ idw, hidw := ⟪idₛ(w)⟫ using J
  obtain ⟨j,hj⟩ := ZF.countable_product_l J Z hw ⟨idw,hidw.1⟩ ⟨idw,hidw.1⟩ prod
  exact ZF.exists_compositionInjection Z J hInj hj


/-- A weak initial segment of a Hartogs-indexed union has countably many
sections. Countability here is witnessed by an internal injection. -/
theorem gh_dc_hartogs_initial_union {w κ F D a : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (hartogs : M.IsHartogsNumber J κ w) (ha : M.mem a κ)
    (func : M.IsSetFunction J F)
    (small : ∀ q S, M.mem q κ → M.PairMember J q S F → M.CardinalLessOrEqual J S w)
    (read : ∀ x, M.mem x D ↔ ∃ q S, (q = a ∨ M.mem q a) ∧ M.PairMember J q S F ∧ M.mem x S) :
    M.CardinalLessOrEqual J D w := by
  obtain ⟨b,hbκ,hab⟩ := (Pmax.co_hartogs_omega_limit_l K hw hartogs).2.2 a ha
  letₛ A := ⟪succₛ(a)⟫ with step
  have hb : M.MemberSubset A b := by
    intro q hq
    rcases (step q).mp hq with qa | eq
    · exact (hartogs.1.mem hbκ).transitive a hab q qa
    · exact (Z.1.eq_of_same_members q a eq).symm ▸ hab
  have hAk : M.mem A κ := (hartogs.2 A (KP.successor_isOrdinal K (hartogs.1.mem ha) step)).mpr (by
    obtain ⟨f,hf⟩ := (hartogs.2 b (hartogs.1.mem hbκ)).mp hbκ
    obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z J hb
    exact ZF.exists_compositionInjection Z J hg hf)
  have hwA := (hartogs.2 A (hartogs.1.mem hAk)).mp hAk
  refine gh_dc_countable_indexed_union Z hw dc hwA func (fun q S qA =>
    small q S (hartogs.1.transitive A hAk q qA)) ?_
  intro x
  rw [read x]
  refine exists_congr fun q => exists_congr fun S => and_congr_left' ?_
  exact ⟨fun h => (step q).mpr (h.elim (fun eq => .inr (eq ▸ fun _ => Iff.rfl)) .inl),
    fun h => ((step q).mp h).elim .inr (fun e => .inl (Z.1.eq_of_same_members q a e))⟩

/-- Rank each member of the union by its first section. Under DC every
weak initial slice of this internal ordinal rank is countable. -/
theorem gh_dc_hartogs_union_rank {w κ F E : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (hartogs : M.IsHartogsNumber J κ w) (func : M.IsSetFunction J F)
    (small : ∀ q S, M.mem q κ → M.PairMember J q S F → M.CardinalLessOrEqual J S w)
    (read : ∀ x, M.mem x E ↔ ∃ q S, M.mem q κ ∧ M.PairMember J q S F ∧ M.mem x S) :
    ∃ r, M.IsSetFunctionFromTo J r E κ ∧
      ∀ a, M.mem a κ → ∃ D, (∀ x, M.mem x D ↔ ∃ q, (q = a ∨ M.mem q a) ∧ M.PairMember J x q r) ∧
        M.CardinalLessOrEqual J D w := by
  letₛ r := ⟪x ∈ E ↦ q ∈ κ | q ∈ κ ∧ (∃ S, ⟨q,S⟩[_] ∈ F ∧ x ∈ S) ∧
    ∀ p ∈ q, ¬ ∃ T, ⟨p,T⟩[_] ∈ F ∧ x ∈ T⟫ using J with rf, edge
  case total =>
    intro x hx
    obtain ⟨q,S,hq,hqS,hxS⟩ := (read x).mp hx
    letₛ A := ⟪p ∈ κ | ∃ T, ⟨p,T⟩[_] ∈ F ∧ x ∈ T⟫ with readA
    obtain ⟨a,ha,least⟩ := hartogs.1.least_eq_l Z.1
      (fun p (hp : M.mem p A) => ((readA p).mp hp).1)
      ⟨q,(readA q).mpr ⟨hq,S,hqS,hxS⟩⟩
    have haa := (readA a).mp ha
    refine ⟨a,haa.1,haa.2,?_⟩
    intro b hba hex
    have hb := (readA b).mpr ⟨hartogs.1.transitive a haa.1 b hba,hex⟩
    rcases least b hb with eq | hab
    · exact KP.mem_irrefl_d K b (eq ▸ hba)
    · exact KP.mem_irrefl_d K a ((hartogs.1.mem haa.1).transitive b hba a hab)
  case unique =>
    intro x _ a b ha hb
    rcases hartogs.1.compare_eq_l Z.1 ha.1 hb.1 with e | ab | ba
    · exact e
    · exact (hb.2.2 a ab ha.2.1).elim
    · exact (ha.2.2 b ba hb.2.1).elim
  refine ⟨r,rf,?_⟩
  intro a ha
  letₛ D := ⟪x ∈ E | ∃ q, ((∀ y, y ∈ q ↔ y ∈ a) ∨ q ∈ a) ∧ ⟨x,q⟩[_] ∈ r⟫ using J with rd
  have exactD x : M.mem x D ↔ ∃ q, (q = a ∨ M.mem q a) ∧ M.PairMember J x q r := by
    refine (rd x).trans ⟨?_,?_⟩
    · rintro ⟨_,q,qa,xq⟩
      exact ⟨q,qa.imp_left (Z.1.eq_of_same_members q a),xq⟩
    · rintro ⟨q,qa,xq⟩
      exact ⟨rf.input_mem_of_pairMember xq,q,qa.imp_left (fun (e : q = a) y => by simp [e]),xq⟩
  refine ⟨D,exactD,gh_dc_hartogs_initial_union Z hw dc hartogs ha func small ?_⟩
  intro x
  rw [exactD x]
  constructor
  · rintro ⟨q,qa,xq⟩
    obtain ⟨S,hqS,hxS⟩ := ((edge x q).mp xq).2.2.1
    exact ⟨q,S,qa,hqS,hxS⟩
  · rintro ⟨q,S,qa,qS,xS⟩
    have hq := qa.elim (fun e => e.symm ▸ ha) (hartogs.1.transitive a ha q)
    obtain ⟨p,hp,xp⟩ := rf.2.2 x ((read x).mpr ⟨q,S,hq,qS,xS⟩)
    have hpa : p = a ∨ M.mem p a := by
      rcases hartogs.1.compare_eq_l Z.1 hp ha with e | pa | ap
      · exact .inl e
      · exact .inr pa
      · have qp := qa.elim (fun e => e.symm ▸ ap) (fun qA => (hartogs.1.mem hp).transitive a ap q qA)
        exact (((edge x p).mp xp).2.2.2 q qp ⟨S,qS,xS⟩).elim
    exact ⟨p,hpa,xp⟩


end UltimateL.Intro.RankMarker
