import UltimateL_FiniteRound

/-! # A bounded name for the continuous image and its finite approximations -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

variable {ω R X T g B E P U b L K D α β J Y Q S H W F f : M.Domain}

def Digits (P K L R g D : M.Domain) : Prop :=
  ∀ p z, Entry_d M p z D ↔ M.mem p P ∧ M.mem z K ∧
    ∃ V n m, Entry_d M p V L ∧ KPair_d M z n m ∧ ConstantOn (M := M) R g n m V

include C in
theorem digits_exist (P K L R g : M.Domain) : ∃ D, Digits (M := M) P K L R g D := by
  have zf := Z
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z I P K
  obtainₛ D,h := ⟪a ∈ A | ∃ p z V n m, kpair0_sat_l(a,p,z) ∧
    entry_sat_l(p,V,L) ∧ kpair0_sat_l(z,n,m) ∧ ConstantOn(R,g,n,m,V)⟫
  refine ⟨D,fun p z => ⟨?_,?_⟩⟩
  · rintro ⟨a,pr,ha⟩
    obtain ⟨aA,p',z',V,n,m,pr',pv,k,c⟩ := (h a).mp ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    obtain ⟨q,hq,t,ht,pair⟩ := (prod a).mp aA
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pair
    exact ⟨hq,ht,V,n,m,pv,k,c⟩
  · rintro ⟨hp,hz,V,n,m,pv,k,c⟩
    obtain ⟨a,pr⟩ := I.total p z
    exact ⟨a,pr,(h a).mpr ⟨(prod a).mpr ⟨p,hp,z,hz,pr⟩,p,z,V,n,m,pr,pv,k,c⟩⟩

set_predicate Round / round_m (Q S f K D R g n A p A' p' V') in M :=
  ⟪A ⊆ A' ∧ p ⊆ p' ∧ Served(Q,S,A,A',p') ∧ CloseStep(f,n,A,A') ∧
    ∃ t ∈ A', t ∈ Q ∧ t ⊆ p' ∧ ∃ z ∈ K, ∃ m, kpair0_sat_l(z,n,m) ∧
      entry_sat_l(t,z,D) ∧ ConstantOn(R,g,n,m,V')⟫

variable (hw : M.IsOmega ω) (low : Levy Z ω α Y P U) (high : Levy Z ω β J Q S)
    (real : Baire_d I ω R) (opens : OpenPoset (M := M) X T B E)
    (cont : Continuous (M := M) ω R X T g) (lab : Labels (M := M) B E P U b L)
    (digit : Digits (M := M) P K L R g D)

include low high real opens cont lab digit in
theorem digits_agree (oa : M.IsOrdinal α) {t u z y n m j r : M.Domain}
    (tz : Entry_d M t z D) (uy : Entry_d M u y D)
    (zn : KPair_d M z n m) (yn : KPair_d M y n j)
    (hr : M.mem r Q) (tr : M.MemberSubset t r) (ur : M.MemberSubset u r) : m = j := by
  obtain ⟨ht,_,V,_,_,tv,k,c⟩ := (digit _ _).mp tz
  obtain ⟨hu,_,A,_,_,ua,k',c'⟩ := (digit _ _).mp uy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M zn k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yn k'
  obtain ⟨x,xv,xa⟩ := lab.compatible _ _ _ _ tv ua (common_front C low high oa ht hu hr tr ur)
  obtain ⟨s,hs,xs,sm⟩ := c x xv
  obtain ⟨v,hv,xv',vj⟩ := c' x xa
  have eq := cont.1.2.2 x (opens.subset (lab.bounds _ _ tv).2.1 x xv) s hs v hv xs xv'
  subst v
  exact ((real.2 s).mp hs).1.2 _ _ _ sm vj

include hw in
theorem finite_join {A B : M.Domain} (a : M.MemberSubset A W) (b : M.MemberSubset B W)
    (fa : Finite_d I ω A) (fb : Finite_d I ω B) :
    ∃ V, M.MemberSubset V W ∧ Finite_d I ω V ∧ M.MemberSubset A V ∧ M.MemberSubset B V := by
  have zf := Z
  obtainₛ V,h := ⟪A ∪ B⟫
  exact ⟨V,fun x hx => ((h x).mp hx).elim (a x) (b x),ZF.finite_union_l I Z hw fa fb h,
    fun x hx => (h x).mpr (.inl hx),fun x hx => (h x).mpr (.inr hx)⟩

include hw in
theorem finite_add {A x : M.Domain} (a : M.MemberSubset A W) (fa : Finite_d I ω A)
    (hx : M.mem x W) :
    ∃ V, M.MemberSubset V W ∧ Finite_d I ω V ∧ M.MemberSubset A V ∧ M.mem x V := by
  obtain ⟨V,h⟩ := KP.exists_insert (ZF.modelsKP Z) A x
  exact ⟨V,fun y hy => ((h y).mp hy).elim (a y) (fun e => e.symm ▸ hx),
    ZF.finite_insert_l I Z hw fa h,fun y hy => (h y).mpr (.inl hy),(h x).mpr (.inr rfl)⟩


include hw low high real opens cont lab digit in
theorem run_round (ab : M.MemberSubset α β)
    (prod : M.IsCartesianProduct I K ω ω) (incl : M.MemberSubset Q W)
    (fn : M.IsSetFunctionFromTo I f F W) (large : Labels (M := M) B E Q S b H)
    (project : ∀ q V, Entry_d M q V H → ∃ p, Entry_d M p V L ∧ M.MemberSubset p q)
    {n A p V O : M.Domain} (hn : M.mem n ω) (sub : M.MemberSubset A W)
    (fin : Finite_d I ω A) (pv : Entry_d M p V H) (ho : M.mem O B) (ov : M.MemberSubset O V) :
    ∃ A' p' V', M.MemberSubset A' W ∧ Finite_d I ω A' ∧ M.mem p' A' ∧
      Entry_d M p' V' H ∧ M.MemberSubset V' O ∧ Round (M := M) Q S f K D R g n A p A' p' V' := by
  obtain ⟨x,hx⟩ := ((opens.carrier _).mp ho).2
  obtain ⟨r,hr,xr⟩ := cont.1.2.1 x (opens.subset ho x hx)
  obtain ⟨m,hm,nm⟩ := (fn0_of_function_l (ZF.modelsKP Z) ((real.2 r).mp hr)).2.1 n hn
  obtain ⟨U',hu,_,uo,con⟩ := opens.shrink cont ho hx hr xr hn hm nm
  have uo' := ((opens.order _ _).mp uo).2.2
  obtain ⟨q,V₁,qv,pq,vu⟩ := large.move _ _ pv _ hu (fun y h => ov y (uo' y h))
  obtain ⟨s,hs,qs,N,nq,nf,ok⟩ := serve_finite Z hw high (large.bounds _ _ qv).1 fin
  obtain ⟨p',V',ep,sp,vv⟩ := large.meet _ _ qv _ hs qs
  obtain ⟨t,tv,tp⟩ := project _ _ ep
  have tq := initial_carrier C low high ab t (lab.bounds _ _ tv).1
  obtain ⟨Y',yw,yf,cl⟩ := close_finite Z hw hn fin fn
  obtain ⟨A₁,s₁,f₁,a₁,n₁⟩ := finite_join C hw sub (fun y hy => incl y (nq y hy)) fin nf
  obtain ⟨A₂,s₂,f₂,a₂,y₂⟩ := finite_join C hw s₁ yw f₁ yf
  obtain ⟨A₃,s₃,f₃,a₃,t₃⟩ := finite_add C hw s₂ f₂ (incl t tq)
  obtain ⟨A',s',f',a',hp'⟩ := finite_add C hw s₃ f₃ (incl p' (large.bounds _ _ ep).1)
  have con' : ConstantOn (M := M) R g n m V' := fun y h => con y (vu y (vv y h))
  obtain ⟨z,k⟩ := I.total n m
  have hz := (prod z).mpr ⟨n,hn,m,hm,k⟩
  refine ⟨A',p',V',s',f',hp',ep,fun y h => uo' y (vu y (vv y h)),
    fun y h => a' y (a₃ y (a₂ y (a₁ y h))),fun y h => sp y (qs y (pq y h)),?_,?_,
    t,a' t t₃,tq,tp,z,hz,m,k,(digit _ _).mpr ⟨(lab.bounds _ _ tv).1,hz,V',n,m,tv,k,con'⟩,con'⟩
  · intro d hd den
    obtain ⟨u,un,uq,ud,us⟩ := ok d hd den
    exact ⟨u,a' u (a₃ u (a₂ u (n₁ u un))),uq,ud,fun y h => sp y (us y h)⟩
  · exact fun h y e hs' => a' y (a₃ y (y₂ y (cl h y e hs')))

end UltimateL.Intro.WeakCollapse
