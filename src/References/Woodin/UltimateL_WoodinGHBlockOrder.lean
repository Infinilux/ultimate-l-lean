import UltimateL_WoodinGHOmegaBlocks
import YesMetaZFC.SetTheory.Ord.Arithmetic.Order
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Two consecutive copies of a small well-order -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {A R B P S ω κ θ : M.Domain}

/-- Compare block numbers before looking at positions within a block. -/
def GhLex (A R B S : M.Domain) : Prop :=
  ∀ p q i j u v, M.mem i A → M.mem j A → M.mem u B → M.mem v B →
    (J).Codes p i u → (J).Codes q j v → (Rd_entry_d p q S ↔ M.mem u v ∨ (u = v ∧ Rd_entry_d i j R))

include Z in
theorem gh_block_order (order : M.IsSetCodedWellOrder J R A)
    (ob : M.IsOrdinal B) (prod : M.IsCartesianProduct J P A B) :
    ∃ S, M.IsSetCodedWellOrder J S P ∧ GhLex Z A R B S := by
  obtain ⟨T,_,lt,wo,_⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J ob
    (show M.MemberSubset B B from fun _ h => h)
  obtainₛ S,sr,law := ⟪p, q ∈ P | ∃ i ∈ A, ∃ u ∈ B, ∃ j ∈ A, ∃ v ∈ B,
    kpair0_sat_l(p,i,u) ∧ kpair0_sat_l(q,j,v) ∧ (u ∈ v ∨ (GhEqual(u,v) ∧ rd_entry0_sat_l(i,j,R)))⟫ using J
  have lex : GhLex Z A R B S := by
    intro p q i j u v ia ja ub vb pi qj
    constructor
    · intro pq
      obtain ⟨_,_,_,_,_,_,_,_,_,_,pi',qj',h⟩ := (law p q).mp pq
      obtain ⟨rfl,rfl⟩ := J.injective pi pi'
      obtain ⟨rfl,rfl⟩ := J.injective qj qj'
      exact h
    · intro h
      exact (law p q).mpr ⟨(prod p).mpr ⟨i,ia,u,ub,pi⟩,(prod q).mpr ⟨j,ja,v,vb,qj⟩,
        i,ia,u,ub,j,ja,v,vb,pi,qj,h⟩
  have lin : M.IsLinearOrderProduct J P S A R B T := by
    refine ⟨order.linear,wo.linear,prod,sr.1,?_⟩
    intro p q
    constructor
    · intro pq
      obtain ⟨_,_,i,ia,u,ub,j,ja,v,vb,pi,qj,h⟩ := (law p q).mp pq
      refine ⟨i,ia,u,ub,j,ja,v,vb,pi,qj,?_⟩
      rcases h with uv | ⟨rfl,ij⟩
      · exact .inl ((lt u v).mpr ⟨ub,vb,uv⟩)
      · exact .inr ⟨fun _ => Iff.rfl,ij⟩
    · rintro ⟨i,ia,u,ub,j,ja,v,vb,pi,qj,h⟩
      exact (lex p q i j u v ia ja ub vb pi qj).mpr
        (h.imp (fun h => ((lt u v).mp h).2.2) (fun h => ⟨Z.1.eq_of_same_members u v h.1,h.2⟩))
  refine ⟨S,⟨lin.isSetCodedLinearOrder Z.1,?_⟩,lex⟩
  intro D dp ne
  obtainₛ H,h := ⟪u ∈ B | ∃ i ∈ A, ∃ p ∈ D, kpair0_sat_l(p,i,u)⟫
  obtain ⟨q,qd⟩ := ne
  obtain ⟨j,ja,v,vb,qj⟩ := (prod q).mp (dp q qd)
  obtain ⟨u,uh,least⟩ := ob.least_eq_l Z.1 (fun x hx => ((h x).mp hx).1)
    ⟨v,(h v).mpr ⟨vb,j,ja,q,qd,qj⟩⟩
  obtain ⟨ub,k,ka,p,pd,pk⟩ := (h u).mp uh
  obtainₛ L,l := ⟪i ∈ A | ∃ p ∈ D, kpair0_sat_l(p,i,u)⟫
  obtain ⟨i,il,first⟩ := order.least L (fun x hx => ((l x).mp hx).1)
    ⟨k,(l k).mpr ⟨ka,p,pd,pk⟩⟩
  obtain ⟨ia,a,ad,ai⟩ := (l i).mp il
  refine ⟨a,ad,?_⟩
  intro b bd
  obtain ⟨m,ma,t,tb,bm⟩ := (prod b).mp (dp b bd)
  have edge := lex a b i m u t ia ma ub tb ai bm
  rcases least t ((h t).mpr ⟨tb,m,ma,b,bd,bm⟩) with rfl | ut
  · rcases first m ((l m).mpr ⟨ma,b,bd,bm⟩) with eq | im
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      exact .inl ((J.unique ai bm) ▸ fun _ => Iff.rfl)
    · exact .inr (edge.mpr (.inr ⟨rfl,im⟩))
  · exact .inr (edge.mpr (.inl ut))

theorem gh_blocks_small (hw : M.IsOmega ω) (wk : M.mem ω κ) (ord : M.IsOrdinal κ)
    (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ) (bw : M.MemberSubset B ω)
    (prod : M.IsCartesianProduct J P A B) : ∃ ν, M.mem ν κ ∧ M.CardinalLessOrEqual J P ν := by
  obtain ⟨ν,vk,inf,tn,wn⟩ := ZF.common_cardinal_l J Z ord wk tk wk
  obtain ⟨f,ff⟩ := small
  obtain ⟨g,gf⟩ := tn
  obtain ⟨e,ef⟩ := wn
  obtain ⟨t,tf⟩ := ZF.exists_inclusionInjection Z J bw
  exact ⟨ν,vk,ZF.infinite_product_l J Z hw inf (ZF.exists_compositionInjection Z J ff gf)
    (ZF.exists_compositionInjection Z J tf ef) prod⟩

#print axioms gh_block_order
#print axioms gh_blocks_small
end UltimateL.Intro.RankMarker
