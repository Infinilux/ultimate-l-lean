import UltimateL_WoodinRemark44ContinuousPreimages
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! The concrete countable Baire basis and its code graph have a
single countable transitive enclosure in ZF. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
open UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

private theorem countable_pair_enclosure {ω A : M.Domain}
    (hw : M.IsOmega ω) (trA : M.TransitiveSet A) (small : M.CardinalLessOrEqual I A ω) :
    ∃ C, M.TransitiveSet C ∧ M.CardinalLessOrEqual I C ω ∧ M.MemberSubset A C ∧
      (∀ p x y, M.mem x A → M.mem y A → KPair_d M p x y → M.mem p C) := by
  obtainₛ P,hP := ⟪A × A⟫ using I
  have pc := ZF.countable_product_l I Z hw small small hP
  obtainₛ U,ran,g,gF,gread := ⟪p ∈ P ↦ q | ∃ x ∈ A, ∃ y ∈ A,
    kpair0_sat_l(p,x,y) ∧ pair0_sat_l(q,x,y)⟫ using I
  case total =>
    intro p hp
    obtain ⟨x,hx,y,hy,pair⟩ := (hP p).mp hp
    obtain ⟨q,hq⟩ := KP.exists_pair (ZF.modelsKP Z) x y
    exact ⟨q,x,hx,y,hy,pair,hq⟩
  case unique =>
    rintro p _ q r ⟨x,_,y,_,px,pq⟩ ⟨a,_,b,_,pa,pr⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px pa
    exact Z.1.eq_of_same_members q r (fun t => (pq t).trans (pr t).symm)
  have uc := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) pc gF
    (fun q hq => ((ran q).mp hq).imp fun p hp => ⟨hp.1,(gread p q).mpr hp⟩)
  have uMem q : M.mem q U ↔ ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ Pair_d M q x y := by
    constructor
    · rintro h
      obtain ⟨_,_,x,hx,y,hy,_,pair⟩ := (ran q).mp h
      exact ⟨x,hx,y,hy,pair⟩
    · rintro ⟨x,hx,y,hy,pair⟩
      obtain ⟨p,hp⟩ := I.total x y
      exact (ran q).mpr ⟨p,(hP p).mpr ⟨x,hx,y,hy,hp⟩,x,hx,y,hy,hp,pair⟩
  obtainₛ B,hB := ⟪A ∪ U⟫
  obtainₛ C,hC := ⟪B ∪ P⟫
  have bc := ZF.countable_union_two_l I Z hw small uc hB
  have cc := ZF.countable_union_two_l I Z hw bc pc hC
  have inA (x) (hx : M.mem x A) := (hC x).mpr (.inl ((hB x).mpr (.inl hx)))
  refine ⟨C,?_,cc,inA,fun p x y hx hy hp => (hC p).mpr (.inr ((hP p).mpr ⟨x,hx,y,hy,hp⟩))⟩
  intro p hp s hs
  rcases (hC p).mp hp with h | h
  · rcases (hB p).mp h with h | h
    · exact inA s (trA p h s hs)
    · obtain ⟨x,hx,y,hy,pair⟩ := (uMem p).mp h
      exact inA s (((pair s).mp hs).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  · obtain ⟨x,hx,y,hy,kp⟩ := (hP p).mp h
    obtain ⟨tx,ty,st,dt,sh⟩ := kp
    rcases (sh s).mp hs with rfl | rfl
    · exact (hC s).mpr (.inl ((hB s).mpr (.inr ((uMem s).mpr ⟨x,hx,x,hx,
        fun u => (st u).trans ⟨Or.inl,fun h => h.elim id id⟩⟩))))
    · exact (hC s).mpr (.inl ((hB s).mpr (.inr ((uMem s).mpr ⟨x,hx,y,hy,dt⟩))))

private theorem countable_transitive_insert {ω A a : M.Domain}
    (hw : M.IsOmega ω) (trA : M.TransitiveSet A)
    (count : M.CardinalLessOrEqual I A ω) (sub : M.MemberSubset a A) :
    ∃ B, M.TransitiveSet B ∧ M.CardinalLessOrEqual I B ω ∧
      M.MemberSubset A B ∧ M.mem a B := by
  obtainₛ B,hB := ⟪A ∪ {a}⟫
  refine ⟨B,?_,ZF.countable_insert_l I Z hw count hB,
    fun x hx => (hB x).mpr (.inl hx),(hB a).mpr (.inr rfl)⟩
  intro x hx y hy
  exact (hB y).mpr (.inl (((hB x).mp hx).elim (fun h => trA x h y hy) (fun h => sub y (h ▸ hy))))

/-- A valid Baire basis can be enclosed in one actual countable
transitive set, with an actual injection of the whole enclosure into ω. -/
theorem countable_baire_basis_carrier {ω R : M.Domain} (real : Baire_d I ω R) :
    ∃ b : Basis M, b.Valid Z R ∧ b.w = ω ∧ ∃ C ι, M.TransitiveSet C ∧
      M.IsSetInjectionFromTo I ι C ω ∧
      M.mem b.w C ∧ M.mem b.T C ∧ M.mem b.U C ∧ M.mem b.V C ∧ M.mem b.E C ∧ M.mem b.d C := by
  have hw := real.1
  obtain ⟨b,basis⟩ := basis_exists Z real
  have bw := basis.reals.1.eq_l Z.1 hw
  obtain ⟨id,idF,_⟩ := ZF.exists_identityBijection Z I ω
  have wc : M.CardinalLessOrEqual I ω ω := ⟨id,idF⟩
  obtain ⟨K₀,k₀,k₀c,w₀,p₀⟩ := countable_pair_enclosure Z hw
    (hw.transitive (ZF.modelsKP Z)) wc
  have numbered : Fseq_space_d I ω ω b.T := by simpa only [bw] using basis.finite
  obtain ⟨n,hn⟩ := gs_number_exists_l I Z hw numbered
  have tc : M.CardinalLessOrEqual I b.T ω := ⟨n,hn.function⟩
  obtainₛ K₁,h₁ := ⟪K₀ ∪ b.T⟫
  have k₁c := ZF.countable_union_two_l I Z hw k₀c tc h₁
  have t₁ : M.MemberSubset b.T K₁ := fun t ht => (h₁ t).mpr (.inr ht)
  have w₁ : M.MemberSubset ω K₁ := fun x hx => (h₁ x).mpr (.inl (w₀ x hx))
  have k₁ : M.TransitiveSet K₁ := by
    intro x hx y hy
    apply (h₁ y).mpr
    rcases (h₁ x).mp hx with h | h
    · exact .inl (k₀ x h y hy)
    · obtain ⟨i,iw,xf⟩ := (numbered x).mp h
      obtain ⟨u,v,uv⟩ := xf.1.1 y hy
      have e : M.PairMember I u v x := ⟨y,uv,hy⟩
      exact .inl (p₀ y u v (hw.transitive (ZF.modelsKP Z) i iw u (xf.input_mem_of_pairMember e))
        (xf.output_mem_of_pairMember e) uv)
  obtain ⟨K₂,k₂,k₂c,i₂,p₂⟩ := countable_pair_enclosure Z hw k₁ k₁c
  have u₂ : M.MemberSubset b.U K₂ := by
    intro p hp
    obtain ⟨x,hx,y,hy,hp⟩ := (basis.two p).mp hp
    exact p₂ p x y (t₁ x hx) (t₁ y hy) hp
  obtain ⟨K₃,k₃,k₃c,i₃,p₃⟩ := countable_pair_enclosure Z hw k₂ k₂c
  have v₃ : M.MemberSubset b.V K₃ := by
    intro p hp
    obtain ⟨x,hx,y,hy,hp⟩ := (basis.three p).mp hp
    exact p₃ p x y (i₂ x (t₁ x hx)) (u₂ y hy) hp
  obtain ⟨K₄,k₄,k₄c,i₄,p₄⟩ := countable_pair_enclosure Z hw k₃ k₃c
  have e₄ : M.MemberSubset b.E K₄ := by
    intro p hp
    obtain ⟨x,y,pair⟩ := basis.index.1.1.1 p hp
    have edge : M.PairMember I x y b.E := ⟨p,pair,hp⟩
    exact p₄ p x y (v₃ x (basis.index.1.input_mem_of_pairMember edge))
      (i₃ y (i₂ y (w₁ y (bw ▸ basis.index.1.output_mem_of_pairMember edge)))) pair
  obtain ⟨C₁,c₁,c₁c,s₁,eC₁⟩ := countable_transitive_insert Z hw k₄ k₄c e₄
  obtain ⟨C₂,c₂,c₂c,s₂,vC₂⟩ := countable_transitive_insert Z hw c₁ c₁c
    (fun x hx => s₁ x (i₄ x (v₃ x hx)))
  obtain ⟨C₃,c₃,c₃c,s₃,uC₃⟩ := countable_transitive_insert Z hw c₂ c₂c
    (fun x hx => s₂ x (s₁ x (i₄ x (i₃ x (u₂ x hx)))))
  obtain ⟨C₄,c₄,c₄c,s₄,tC₄⟩ := countable_transitive_insert Z hw c₃ c₃c
    (fun x hx => s₃ x (s₂ x (s₁ x (i₄ x (i₃ x (i₂ x (t₁ x hx)))))))
  obtain ⟨C,c,cC,s,wC⟩ := countable_transitive_insert Z hw c₄ c₄c (a := ω)
    (fun x hx => s₄ x (s₃ x (s₂ x (s₁ x (i₄ x (i₃ x (i₂ x (w₁ x hx))))))))
  obtain ⟨ι,ιF⟩ := cC
  have dc : M.mem b.d C := c ω wC b.d (bw ▸ basis.digit)
  exact ⟨b,basis,bw,C,ι,c,ιF,bw.symm ▸ wC,s b.T tC₄,s b.U (s₄ b.U uC₃),
    s b.V (s₄ b.V (s₃ b.V vC₂)),s b.E (s₄ b.E (s₃ b.E (s₂ b.E eC₁))),dc⟩

open YesMetaZFC.SetTheory.Internal

/-- A genuine target-side countable basis is fixed when its transitive
carrier is in the elementary range and its counting graph belongs to
the target. No counting graph in the source is presupposed. -/
theorem powerset_trace_wadge_preimage_of_target_basis
    {ω R U B d e T V j P Γ A f C C₀ ι : M.Domain} {b : Basis M}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I d U T)
    (elem : Smap_d I ω e d B U j)
    (powerset : M.IsPowerSetOf P R) (pΓ : M.PairMember I Γ P j)
    (RR : M.PairMember I R R j) (aA : M.PairMember I A A j)
    (rfix : ∀ r, M.mem r R → M.PairMember I r r j)
    (basis : b.Valid Z R) (wB : M.mem ω B) (cC : M.PairMember I C₀ C j)
    (cTr : M.TransitiveSet C) (iU : M.mem ι U) (count : M.IsSetInjectionFromTo I ι C ω)
    (carried : M.mem b.w C ∧ M.mem b.T C ∧ M.mem b.U C ∧ M.mem b.V C ∧ M.mem b.E C ∧ M.mem b.d C)
    (cont : Cont_d I b.T R f) : ∃ Y, M.mem Y Γ ∧ Ip_d I R f A Y := by
  obtain ⟨_,_,_,covers⟩ := elem.countable_preimage_l Z hω trB trU source target wB cC iU count
  have preserves x y a b (xa : M.PairMember I x a j) (yb : M.PairMember I y b j) :=
    elem.member_l I Z hω source target xa yb
  have fix := (mem_embedding_fixed_l Z trB elem.1 preserves cTr
    (fun x hx => (covers x hx).imp fun y h => h.2)).2
  apply powerset_trace_continuous_preimages Z hω trU trB source target elem powerset pΓ RR aA
    rfix basis ?_ cont
  intro t ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fix b.w carried.1
  · exact fix b.T carried.2.1
  · exact fix b.U carried.2.2.1
  · exact fix b.V carried.2.2.2.1
  · exact fix b.E carried.2.2.2.2.1
  · exact fix b.d carried.2.2.2.2.2

end UltimateL.Intro.Remark44.Bounded

