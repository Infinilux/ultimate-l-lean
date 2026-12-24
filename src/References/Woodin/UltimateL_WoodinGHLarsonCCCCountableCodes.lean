import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.DependentChoice

/-! A countable subset of X≤2^ω is coded by two actual ground reals.
One records the used numerical slots, the other their real-valued entries. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonSequenceBit / ghLarsonSequenceBit_m (A g f i n) in M :=
  ⟪∃ x ∈ A, ∃ r, rd_entry0_sat_l(x,i,g) ∧ rd_entry0_sat_l(x,r,f) ∧ n ∈ r⟫

private set_predicate GhLarsonSmallSetCode / ghLarsonSmallSetCode_m (w A f c) in M using J, Z.1 :=
  ⟪∃ g L T, Formula.satisfies_isInjectionFromTo_iff(g,A,w) ∧ kpair0_sat_l(c,L,T) ∧
    (∀ i, i ∈ L ↔ ∃ x ∈ A, rd_entry0_sat_l(x,i,g)) ∧
    ∀ p, p ∈ T ↔ ∃ i ∈ w, ∃ n ∈ w, kpair0_sat_l(p,i,n) ∧ GhLarsonSequenceBit(A,g,f,i,n)⟫

include Z in
theorem gh_larson_countable_subsets_bound (C : M.Models ZFC)
    {w κ X R A : M.Domain} (hw : M.IsOmega w) (hk : M.IsInfiniteCardinal J w κ)
    (pow : M.IsPowerSetOf R w) (rc : M.CardinalLessOrEqual J R κ)
    (xc : M.CardinalLessOrEqual J X R)
    (members : ∀ a, M.mem a A → M.MemberSubset a X ∧ M.CardinalLessOrEqual J a w) :
    M.CardinalLessOrEqual J A κ := by
  obtain ⟨f,ff⟩ := xc
  obtainₛ ww,wp := ⟪w × w⟫ using J
  obtainₛ Q,qp := ⟪𝒫(ww)⟫
  obtainₛ D,dp := ⟪R × Q⟫ using J
  have idw : M.CardinalLessOrEqual J w w :=
    ZF.exists_inclusionInjection Z J (fun _ h => h)
  obtain ⟨h,hh⟩ := ZF.countable_product_l J Z hw idw idw wp
  obtain ⟨j,jj⟩ := ZF.power_injection_l J Z qp pow hh
  obtain ⟨k,kk⟩ := rc
  have dc := ZF.infinite_product_l J Z hw hk ⟨k,kk⟩ (ZF.exists_compositionInjection Z J jj kk) dp
  obtainₛ U,uu := ⟪A ∪ D⟫
  obtainₛ S,_sr,read := ⟪a,c ∈ U | a ∈ A ∧ c ∈ D ∧ GhLarsonSmallSetCode(w,a,f,c)⟫ using J
  have total a (aA : M.mem a A) : ∃ c, M.mem c D ∧ Rd_entry_d a c S := by
    obtain ⟨_,g,gg⟩ := members a aA
    obtainₛ L,ll := ⟪i ∈ w | ∃ x ∈ a, rd_entry0_sat_l(x,i,g)⟫
    have slots i : M.mem i L ↔ ∃ x, M.mem x a ∧ Rd_entry_d x i g :=
      (ll i).trans ⟨And.right,fun ⟨x,xa,xi⟩ => ⟨gg.1.output_mem_of_pairMember xi,x,xa,xi⟩⟩
    obtainₛ T,tt := ⟪p ∈ ww | ∃ i ∈ w, ∃ n ∈ w, kpair0_sat_l(p,i,n) ∧ GhLarsonSequenceBit(a,g,f,i,n)⟫
    have bits p : M.mem p T ↔ ∃ i, M.mem i w ∧ ∃ n, M.mem n w ∧
        KPair_d M p i n ∧ GhLarsonSequenceBit (M:=M) a g f i n :=
      (tt p).trans ⟨And.right,fun ⟨i,iw,n,nw,tag,h⟩ => ⟨(wp p).mpr ⟨i,iw,n,nw,tag⟩,i,iw,n,nw,tag,h⟩⟩
    obtain ⟨c,ct⟩ := J.total L T
    have cD := (dp c).mpr ⟨L,(pow L).mpr (fun i il => ((ll i).mp il).1),
      T,(qp T).mpr (fun p pt => ((tt p).mp pt).1),ct⟩
    exact ⟨c,cD,(read a c).mpr ⟨(uu a).mpr (.inl aA),(uu c).mpr (.inr cD),
      aA,cD,g,L,T,gg,ct,slots,bits⟩⟩
  obtain ⟨F,Ff,choose⟩ := ZFC.uniformize_l J C total
  have decode {a c} (ac : Rd_entry_d a c F) :
      GhLarsonSmallSetCode Z w a f c := ((read a c).mp (choose a c ac)).2.2.2.2
  have get {a b g h L T : M.Domain}
      (aX : M.MemberSubset a X) (bX : M.MemberSubset b X)
      (gg : M.IsSetInjectionFromTo J g a w) (hh' : M.IsSetInjectionFromTo J h b w)
      (aL : ∀ i, M.mem i L ↔ ∃ x, M.mem x a ∧ Rd_entry_d x i g)
      (bL : ∀ i, M.mem i L ↔ ∃ x, M.mem x b ∧ Rd_entry_d x i h)
      (aT : ∀ p, M.mem p T ↔ ∃ i, M.mem i w ∧ ∃ n, M.mem n w ∧
        KPair_d M p i n ∧ GhLarsonSequenceBit (M:=M) a g f i n)
      (bT : ∀ p, M.mem p T ↔ ∃ i, M.mem i w ∧ ∃ n, M.mem n w ∧
        KPair_d M p i n ∧ GhLarsonSequenceBit (M:=M) b h f i n) :
      M.MemberSubset a b := by
    intro x xa
    obtain ⟨i,iw,xi⟩ := gg.1.2.2 x xa
    obtain ⟨y,yb,yi⟩ := (bL i).mp ((aL i).mpr ⟨x,xa,xi⟩)
    obtain ⟨r,rR,xr⟩ := ff.1.2.2 x (aX x xa)
    obtain ⟨s,sR,ys⟩ := ff.1.2.2 y (bX y yb)
    have one {a b g h x y r s : M.Domain}
        (hh : M.IsSetInjectionFromTo J h b w)
        (aT : ∀ p, M.mem p T ↔ ∃ i, M.mem i w ∧ ∃ n, M.mem n w ∧
          KPair_d M p i n ∧ GhLarsonSequenceBit (M:=M) a g f i n)
        (bT : ∀ p, M.mem p T ↔ ∃ i, M.mem i w ∧ ∃ n, M.mem n w ∧
          KPair_d M p i n ∧ GhLarsonSequenceBit (M:=M) b h f i n)
        (xA : M.mem x a) (xi : Rd_entry_d x i g) (yi : Rd_entry_d y i h)
        (xr : Rd_entry_d x r f) (ys : Rd_entry_d y s f) (rR : M.mem r R) :
        M.MemberSubset r s := by
      intro n nr
      have nw := (pow r).mp rR n nr
      obtain ⟨p,pt⟩ := J.total i n
      obtain ⟨i',_,n',_,pt',v,_,r',vi,vr,nr'⟩ :=
        (bT p).mp ((aT p).mpr ⟨i,iw,n,nw,pt,x,xA,r,xi,xr,nr⟩)
      obtain ⟨rfl,rfl⟩ := J.injective pt pt'
      have e := hh.2 v y i vi yi
      subst v
      exact ff.1.1.2 y r' s vr ys ▸ nr'
    have eq := Z.1.eq_of_same_members r s (fun n =>
      ⟨one hh' aT bT xa xi yi xr ys rR n,one gg bT aT yb yi xi ys xr sR n⟩)
    exact ff.2 x y r xr (eq.symm ▸ ys) ▸ yb
  have inj : M.IsSetInjectionFromTo J F A D := ⟨Ff,fun a b c ac bc => by
    obtain ⟨g,L,T,gg,ct,aL,aT⟩ := decode ac
    obtain ⟨h,L',T',hh,ct',bL,bT⟩ := decode bc
    obtain ⟨rfl,rfl⟩ := J.injective ct ct'
    have aX := (members a (Ff.input_mem_of_pairMember ac)).1
    have bX := (members b (Ff.input_mem_of_pairMember bc)).1
    exact Z.1.eq_of_same_members a b (fun t =>
      ⟨get aX bX gg hh aL bL aT bT t,get bX aX hh gg bL aL bT aT t⟩)⟩
  obtain ⟨g,gg⟩ := dc
  exact ZF.exists_compositionInjection Z J inj gg

#print axioms gh_larson_countable_subsets_bound
end UltimateL.Intro.RankMarker
