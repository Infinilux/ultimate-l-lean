import UltimateL_WoodinGHCodingLadders

/-! The pointclass part of Martin's good coding argument.
Only relations in the model index the unions and intersections.
The decoder records the unique-value part of each coordinate. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge

structure GhShortClosed (R κ Δ : M.Domain) : Prop where
  full : M.mem R Δ
  union : ∀ I θ B U, M.mem θ κ → M.CardinalLessOrEqual J I θ →
    (∀ i, M.mem i I → ∃ V, M.mem V Δ ∧ ∀ x, M.mem x V ↔ M.mem x R ∧ Rd_entry_d i x B) →
    (∀ x, M.mem x U ↔ M.mem x R ∧ ∃ i, M.mem i I ∧ Rd_entry_d i x B) → M.mem U Δ
  inter : ∀ I θ B U, M.mem θ κ → M.CardinalLessOrEqual J I θ →
    (∀ i, M.mem i I → ∃ V, M.mem V Δ ∧ ∀ x, M.mem x V ↔ M.mem x R ∧ Rd_entry_d i x B) →
    (∀ x, M.mem x U ↔ M.mem x R ∧ ∀ i, M.mem i I → Rd_entry_d i x B) → M.mem U Δ

structure GhGoodCode (ω R κ A D Δ : M.Domain) : Prop extends GhDecoder (M := M) ω R κ A D where
  fiber : ∀ i, M.mem i A → ∀ n, M.mem n ω → ∀ v, M.mem v κ →
    ∃ U, M.mem U Δ ∧ ∀ x, M.mem x U ↔ M.mem x R ∧ GhDecode (M := M) D x i n v
  bounded : ∀ i, M.mem i A → ∀ n, M.mem n ω → ∀ U, M.mem U Δ → ∀ f, Map (M := M) ω R f →
    (∀ x, M.mem x U → ∀ y, M.mem y R → Rd_entry_d x y f →
      ∃ v, M.mem v κ ∧ GhDecode (M := M) D y i n v) →
    ∃ η, M.mem η κ ∧ ∀ x, M.mem x U → ∀ y, M.mem y R → Rd_entry_d x y f →
      ∃ v, M.mem v η ∧ GhDecode (M := M) D y i n v

variable {ω R κ θ A S D Δ ξ : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (ord : M.IsOrdinal κ) (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ)
    (closed : GhShortClosed Z R κ Δ) (good : GhGoodCode (M := M) ω R κ A D Δ)

include ord closed good in
theorem gh_digit_class (j m : M.Domain) (ja : M.mem j A) (mw : M.mem m ω) (xk : M.mem ξ κ) :
    ∃ U, M.mem U Δ ∧ ∀ x, M.mem x U ↔ M.mem x R ∧ ∃ v, M.mem v ξ ∧ GhDecode (M := M) D x j m v := by
  obtainₛ G,gprod := ⟪ξ × R⟫ using J
  obtainₛ B,laws := ⟪q ∈ G | ∃ v ∈ ξ, ∃ x ∈ R, kpair0_sat_l(q,v,x) ∧ GhDecode(D,x,j,m,v)⟫
  have rel v x : Rd_entry_d v x B ↔ M.mem v ξ ∧ M.mem x R ∧ GhDecode (M := M) D x j m v := by
    constructor
    · rintro ⟨q,pair,qb⟩
      obtain ⟨_,_,hi,_,xr,pair',d⟩ := (laws q).mp qb
      obtain ⟨rfl,rfl⟩ := J.injective pair pair'
      exact ⟨hi,xr,d⟩
    · rintro ⟨hi,xr,d⟩
      obtain ⟨q,pair⟩ := J.total v x
      exact ⟨q,pair,(laws q).mpr ⟨(gprod q).mpr ⟨v,hi,x,xr,pair⟩,v,hi,x,xr,pair,d⟩⟩
  obtainₛ U,h := ⟪x ∈ R | ∃ v ∈ ξ, GhDecode(D,x,j,m,v)⟫
  refine ⟨U,closed.union ξ ξ B U xk ?_ ?_ ?_,h⟩
  · exact ZF.exists_identityBijection Z J ξ |>.imp fun _ h => h.1
  · intro v vx
    obtain ⟨V,vd,s⟩ := good.fiber j ja m mw v (ord.transitive ξ xk v vx)
    exact ⟨V,vd,fun x => (s x).trans ⟨fun a => ⟨a.1,(rel v x).mpr ⟨vx,a⟩⟩,
      fun a => ((rel v x).mp a.2).2⟩⟩
  · intro x
    exact (h x).trans (and_congr_right fun xr => exists_congr fun v =>
      and_congr_right fun vx => ⟨fun d => (rel v x).mpr ⟨vx,xr,d⟩,fun e => ((rel v x).mp e).2.2⟩)

set_predicate GhPrefixTest / ghPrefixTest_m (D S i n ξ j m x) in M :=
  ⟪(rd_entry0_sat_l(j,i,S) ∨ (GhEqual(j,i) ∧ (m ∈ n ∨ GhEqual(m,n)))) →
    ∃ v ∈ ξ, GhDecode(D,x,j,m,v)⟫

include hw wk ord tk small closed good in
theorem gh_prefix_class (S i n : M.Domain) (xk : M.mem ξ κ) :
    ∃ U, M.mem U Δ ∧ ∀ x, M.mem x U ↔ M.mem x R ∧ GhThrough (M := M) ω A S D x i n ξ := by
  obtainₛ P,prod := ⟪A × ω⟫ using J
  obtain ⟨ν,vk,pv⟩ := gh_blocks_small Z hw wk ord tk small (fun _ h => h) prod
  obtainₛ G,gprod := ⟪P × R⟫ using J
  obtainₛ B,laws := ⟪q ∈ G | ∃ p ∈ P, ∃ x ∈ R, kpair0_sat_l(q,p,x) ∧ ∀ j m, kpair0_sat_l(p,j,m) →
    GhPrefixTest(D,S,i,n,ξ,j,m,x)⟫
  have rel p x : Rd_entry_d p x B ↔ M.mem p P ∧ M.mem x R ∧ ∀ j m, J.Codes p j m → GhPrefixTest (M := M) D S i n ξ j m x := by
    constructor
    · rintro ⟨q,pair,qb⟩
      obtain ⟨_,_,hi,_,xr,pair',d⟩ := (laws q).mp qb
      obtain ⟨rfl,rfl⟩ := J.injective pair pair'
      exact ⟨hi,xr,d⟩
    · rintro ⟨hi,xr,d⟩
      obtain ⟨q,pair⟩ := J.total p x
      exact ⟨q,pair,(laws q).mpr ⟨(gprod q).mpr ⟨p,hi,x,xr,pair⟩,p,hi,x,xr,pair,d⟩⟩
  obtainₛ U,h := ⟪x ∈ R | GhThrough(ω,A,S,D,x,i,n,ξ)⟫
  have test p j m x (hp : M.mem p P) (pj : J.Codes p j m) :
      Rd_entry_d p x B ↔ M.mem x R ∧ GhPrefixTest (M := M) D S i n ξ j m x := by
    refine (rel p x).trans ⟨fun a => ⟨a.2.1,a.2.2 j m pj⟩,fun a => ⟨hp,a.1,?_⟩⟩
    intro k l q
    obtain ⟨rfl,rfl⟩ := J.injective pj q
    exact a.2
  refine ⟨U,closed.inter P ν B U vk pv ?_ ?_,h⟩
  · intro p hp
    obtain ⟨j,ja,m,mw,pj⟩ := (prod p).mp hp
    by_cases prior : Rd_entry_d j i S ∨ (j = i ∧ (M.mem m n ∨ m = n))
    · obtain ⟨V,vd,s⟩ := gh_digit_class Z ord closed good j m ja mw xk
      exact ⟨V,vd,fun x => (s x).trans ⟨fun a => ⟨a.1,(test p j m x hp pj).mpr ⟨a.1,fun _ => a.2⟩⟩,
        fun a => ⟨a.1,((test p j m x hp pj).mp a.2).2 prior⟩⟩⟩
    · exact ⟨R,closed.full,fun x => ⟨fun xr => ⟨xr,(test p j m x hp pj).mpr
        ⟨xr,fun b => (prior b).elim⟩⟩,And.left⟩⟩
  · intro x
    refine (h x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
    · intro th p hp
      obtain ⟨j,ja,m,mw,pj⟩ := (prod p).mp hp
      exact (test p j m x hp pj).mpr ⟨xr,th j ja m mw⟩
    · intro all j ja m mw
      obtain ⟨p,pj⟩ := J.total j m
      have hp := (prod p).mpr ⟨j,ja,m,mw,pj⟩
      exact ((test p j m x hp pj).mp (all p hp)).2

#print axioms gh_digit_class
#print axioms gh_prefix_class
end UltimateL.Intro.RankMarker
