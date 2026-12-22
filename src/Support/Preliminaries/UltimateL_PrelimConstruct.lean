import UltimateL_PrelimTowerNames

/-! # Simultaneous realization of the two named forcings (2.3–2.5)
Both well-orders, the algebra code, the space of small sets, the measure,
and both orders of end-extension are sets of the ambient universe. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel

universe u
variable {M : Structure.{u}} (z : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l z
local notation "K" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- A genuine set-coded well-order on the whole supplied carrier. Transport
membership along an injection into an ordinal, and take the least image
of each nonempty subset (no well-order of the entire universe is needed). -/
theorem carrier_well_order (A : M.Domain) :
    ∃ W, M.IsSetRelationOn J W A ∧ M.IsSetCodedWellOrder J W A := by
  have zz := ZFC.models_zf_l z
  obtain ⟨ν,F,ord,fn,onto⟩ := ZFC.ordinal_enum_l z J A
  obtain ⟨e,inj⟩ := ZFC.surjection_bound_l J z fn onto
  obtainₛ W, rel, read := ⟪x, y ∈ A | ∃ i j,
    Formula.satisfies_orderedPairMem_iff(x, i, e) ∧
    Formula.satisfies_orderedPairMem_iff(y, j, e) ∧ i ∈ j⟫ using J
  have un {a x y : M.Domain} (u : M.PairMember J a x e) (v : M.PairMember J a y e) :
      x = y := inj.1.1.2 a x y u v
  have eq {a b i : M.Domain} (u : M.PairMember J a i e) (v : M.PairMember J b i e) :
      M.SameMembers a b := by rw [inj.2 a b i u v]; exact fun _ => Iff.rfl
  refine ⟨W,rel,⟨rel.1,⟨?_,?_⟩,?_⟩,?_⟩
  · intro x _ xx
    obtain ⟨_,_,i,j,xi,xj,ij⟩ := (read x x).mp xx
    exact KP.mem_irrefl_d K j ((un xi xj) ▸ ij)
  · intro x hx y _ t ht xy yt
    obtain ⟨_,_,i,j,xi,yj,ij⟩ := (read x y).mp xy
    obtain ⟨_,_,k,l,yk,tl,kl⟩ := (read y t).mp yt
    have jk := un yj yk
    subst k
    exact (read x t).mpr ⟨hx,ht,i,l,xi,tl,
      (ord.mem (inj.1.output_mem_of_pairMember tl)).transitive j kl i ij⟩
  · intro x hx y hy
    obtain ⟨i,hi,xi⟩ := inj.1.2.2 x hx
    obtain ⟨j,hj,yj⟩ := inj.1.2.2 y hy
    rcases ord.compare_eq_l zz.1 hi hj with rfl | lt | gt
    · exact .inl (eq xi yj)
    · exact .inr (.inl ((read x y).mpr ⟨hx,hy,i,j,xi,yj,lt⟩))
    · exact .inr (.inr ((read y x).mpr ⟨hy,hx,j,i,yj,xi,gt⟩))
  · rintro D sub ⟨x,hx⟩
    obtainₛ S, mem := ⟪i ∈ ν | ∃ y ∈ D, Formula.satisfies_orderedPairMem_iff(y, i, e)⟫ using J
    obtain ⟨i,hi,xi⟩ := inj.1.2.2 x (sub x hx)
    obtain ⟨j,hj,mn⟩ := ord.least_eq_l zz.1 (fun t ht => ((mem t).mp ht).1)
      ⟨i,(mem i).mpr ⟨hi,x,hx,xi⟩⟩
    obtain ⟨_,y,hy,yj⟩ := (mem j).mp hj
    refine ⟨y,hy,?_⟩
    intro t ht
    obtain ⟨l,hl,tl⟩ := inj.1.2.2 t (sub t ht)
    rcases mn l ((mem l).mpr ⟨hl,t,ht,tl⟩) with rfl|lt
    · exact .inl (eq yj tl)
    · exact .inr ((read y t).mpr ⟨sub y hy,sub t ht,j,l,yj,tl,lt⟩)

variable {δ A W θ B U S x y κ : M.Domain}

theorem relation_in_rank (lim : M.IsLimitOrdinal θ) (rank : V_d J θ B)
    (inside : M.mem A B) (rel : M.IsSetRelationOn J W A) : M.mem W B := by
  apply v_relation_mem_l J rank lim inside
  intro p hp
  obtain ⟨a,b,ab⟩ := rel.1 p hp
  obtain ⟨ha,hb⟩ := rel.2 a b ⟨p,ab,hp⟩
  exact ⟨a,ha,b,hb,ab⟩

theorem FineNormal.in_rank (h : FineNormal J δ A S U)
    (lim : M.IsLimitOrdinal θ) (rank : V_d J θ B) (inside : M.mem A B) :
    M.mem S B ∧ M.mem U B := by
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z A
  have s : M.mem S B := v_subset_mem_l J rank (v_power_mem_l J rank lim inside pow)
    (fun y hy => (pow y).mpr ((h.space y).mp hy).1)
  obtain ⟨E,pe⟩ := ZF.exists_powerSet Z S
  exact ⟨s,v_subset_mem_l J rank (v_power_mem_l J rank lim s pe)
    (fun y hy => (pe y).mpr (h.ultra.1.1 y hy))⟩

/-- Right-associated Kuratowski tuples, terminated by a final coordinate. -/
def Tuple (M : Structure.{u}) : List M.Domain → M.Domain → M.Domain → Prop
  | List.nil, t, p => p = t
  | a :: l, t, p => ∃ s, KPair_d M p a s ∧ Tuple M l t s

theorem tuple_in_rank (lim : M.IsLimitOrdinal θ) (rank : V_d J θ B)
    {l : List M.Domain} (inside : ∀ x, x ∈ l → M.mem x B) (last : M.mem x B) :
    ∃ p, M.mem p B ∧ Tuple M l x p := by
  induction l with
  | nil => exact ⟨x,last,rfl⟩
  | cons a l ih =>
    obtain ⟨s,hs,st⟩ := ih (fun y hy => inside y (List.mem_cons_of_mem a hy))
    obtain ⟨p,pair⟩ := (kp_pair_l K).total a s
    exact ⟨p, ZF.v_kpair_mem_l Z lim rank (inside a (.head l)) hs pair, s,pair,st⟩

/-- The code of the low algebra contains its actual carrier, restricted
ordering and all six parameters, not a dummy second coordinate. -/
def Parameters.AlgebraCode (a : Parameters M) (L : M.Domain) : Prop :=
  Tuple M [a.low,L,a.kappa,a.delta,a.lam,a.p,a.tower] a.f a.lowCode

/-- Both side posets, with the actual code of the lower algebra present
among the named constants of the upper algebra. -/
structure Parameters.Realized (a : Parameters M) (I : kpair_convention_l.Interpretation M)
    (L C R H D T : M.Domain) : Prop extends a.Data I where
  lower : a.Lower I L C R
  upper : a.Upper I H D T
  code : a.AlgebraCode L
  ordering : a.relation = (fun x y => Rd_entry_d x y H)
  restriction : ∀ x y, M.PairMember I x y L ↔
    M.mem x a.low ∧ M.mem y a.low ∧ M.PairMember I x y H

/-- Requested input data are retained literally, not just up to
isomorphism of either of the two side forcings. -/
structure Parameters.ForInput (a : Parameters M) (k : Kind)
    (ω κ δ μ₀ θ V P R p f : M.Domain) : Prop where
  kind : a.kind = k
  omega : a.omega = ω
  kappa : a.kappa = κ
  delta : a.delta = δ
  lam : a.lam = μ₀
  theta : a.theta = θ
  rank : a.towerRank = V
  tower : a.tower = P
  order : a.towerOrder = R
  condition : a.p = p
  representative : a.f = f

variable {ω μ₀ μ₁ μ₂ η V P R p f : M.Domain} {k : Kind}

/-- From the specified tower and rank levels, build both actual forcing
graphs. The height θ can be chosen independently for further reflection
requirements; no prior choice of an order or a fine measure is necessary. -/
theorem realize_at_cofinal (sc : Intro.SupercompactAt J δ)
    (tower : Tower J k ω δ V P R) (cond : M.mem p P)
    (above : M.mem δ μ₀) (s₁ : M.IsCardinalSuccessor J μ₁ μ₀)
    (s₂ : M.IsCardinalSuccessor J μ₂ μ₁)
    (sum : M.IsOrdinalAddition J η μ₂ ω) (low : V_d J η A)
    (ki : M.mem κ A) (fi : M.mem f A)
    (lt : M.mem η θ) (reg : WindowCard J δ θ) :
    ∃ a : Parameters M, a.ForInput k ω κ δ μ₀ θ V P R p f ∧
      a.lamPlus = μ₁ ∧ a.lamPlusPlus = μ₂ ∧ a.lowHeight = η ∧ a.low = A ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨ω',hw',card,wd'⟩ := sc.1
  have wd : M.mem ω δ := hw'.eq_l z.1 tower.omega ▸ wd'
  have regular := (inaccessible z sc).1
  have hw := tower.omega
  have ⟨two,lim⟩ := add_omega_limit J Z hw s₂.1.1 sum
  have μη := lim.1.transitive _ two μ₀ (s₂.1.1.transitive _ s₂.2.1 _ s₁.2.1)
  have δη := lim.1.transitive _ μη _ above
  have δi := ZF.v_ordinal_mem_l J Z low δη
  have μi := ZF.v_ordinal_mem_l J Z low μη
  have Pi := tower.in_window Z δη low
  have pi := v_transitive_l J low P Pi p cond
  obtain ⟨Y,middle⟩ := ZF.v_exists_l J Z reg.isCardinal.1
  obtain ⟨γ,hs,_⟩ := ZF.ordinalAddition_existsUnique Z J θ (hw.isOrdinal K)
  obtain ⟨θγ,limit⟩ := add_omega_limit J Z hw reg.isCardinal.1 hs
  obtain ⟨B,high⟩ := ZF.v_exists_l J Z limit.1
  have la := ZF.v_mem_l J Z low high (limit.1.transitive _ θγ _ lt)
  have sub : Sub M A B := (v_transitive_l J high).memberSubset la
  have ma := ZF.v_mem_l J Z middle high θγ
  obtain ⟨S,U,measure⟩ := supercompact_measure_exists z sc Y
  obtain ⟨si,ui⟩ := measure.in_rank z limit high ma
  obtain ⟨H,rh,wh⟩ := carrier_well_order z B
  obtain ⟨L,rl,wl,res⟩ := restrict_wellorder J Z wh sub
  have li := relation_in_rank z limit high la rl
  have named : ∀ x, x ∈ [κ,δ,μ₀,p,P,f] → M.mem x A := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨code,cB,tuple⟩ := tuple_in_rank z limit high
    (l := [A,L,κ,δ,μ₀,p,P]) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact la
      · exact li
      all_goals apply sub; assumption) (sub f fi)
  let a : Parameters M :=
    ⟨k,ω,κ,δ,μ₀,μ₁,μ₂,θ,η,γ,V,Y,A,B,fun x y => Rd_entry_d x y H,
      code,p,P,R,f,S,U⟩
  have highNames : ∀ x, x ∈ a.highNames → M.mem x B := by
    have θi := ZF.v_ordinal_mem_l J Z high θγ
    intro x hx
    simp only [a,Parameters.highNames,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | apply sub; assumption
  have rd : a.RankData J :=
    ⟨tower,wd,regular,above,s₁,s₂,sum,lt,reg,hs,low,middle,high,
      tuple.imp (fun _ h => h.1),named⟩
  have data : a.Data J :=
    ⟨rd,highNames,cond,measure,H,wh,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨C,O,lo,_⟩ := rank_poset_exists z hw wd card lim low rl k named
  obtain ⟨D,T,hi,_⟩ := rank_poset_exists z hw wd card limit high rh k highNames
  have agree : Agree M A a.relation (fun x y => Rd_entry_d x y L) :=
    fun x hx y hy => ⟨fun e => (res x y).mpr ⟨hx,hy,e⟩,fun e => ((res x y).mp e).2.2⟩
  exact ⟨a,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    L,C,O,H,D,T,data,⟨lo,hw,lim,low,rl,wl,agree⟩,
    ⟨hi,hw,limit,high,rh,wh,fun _ _ _ _ => Iff.rfl⟩,tuple,rfl,res⟩

theorem realize_at (sc : Intro.SupercompactAt J δ)
    (tower : Tower J k ω δ V P R) (cond : M.mem p P)
    (above : M.mem δ μ₀) (s₁ : M.IsCardinalSuccessor J μ₁ μ₀)
    (s₂ : M.IsCardinalSuccessor J μ₂ μ₁)
    (sum : M.IsOrdinalAddition J η μ₂ ω) (low : V_d J η A)
    (ki : M.mem κ A) (fi : M.mem f A)
    (lt : M.mem η θ) (reg : M.IsRegularCardinal J θ) :
    ∃ a : Parameters M, a.ForInput k ω κ δ μ₀ θ V P R p f ∧
      a.lamPlus = μ₁ ∧ a.lamPlusPlus = μ₂ ∧ a.lowHeight = η ∧ a.low = A ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  have two := (add_omega_limit J Z tower.omega s₂.1.1 sum).1
  have ltμ := s₂.1.1.transitive _ s₂.2.1 _ s₁.2.1
  have δη := (v_ordinal_l J low).transitive _ two _
    (s₂.1.1.transitive _ ltμ _ above)
  exact realize_at_cofinal z sc tower cond above s₁ s₂ sum low ki fi lt
    (.of_regular reg (reg.isCardinal.1.transitive _ lt _ δη))

end UltimateL.Prelim
