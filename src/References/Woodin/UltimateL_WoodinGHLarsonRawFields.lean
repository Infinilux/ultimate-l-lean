import UltimateL_WoodinGHLarsonFibreChart

/-! A first-order description of the actual unnumbered chart, with no
hidden tuple debris. Every field is uniquely determined by the same
genuine rooted graph and the true local Baire space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonNiceShape / ghLarsonNiceShape_m (τ) in M :=
  ⟪∀ p ∈ τ, ∃ q i n m, kpair0_sat_l(p,q,i) ∧ kpair0_sat_l(i,n,m)⟫

include Z in
theorem gh_larson_nice_eq {τ σ : M.Domain}
    (l : GhLarsonNiceShape (M:=M) τ) (r : GhLarsonNiceShape (M:=M) σ)
    (read : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonNamePair σ p i a) : τ=σ := by
  have sub {τ σ : M.Domain}
      (l : GhLarsonNiceShape (M:=M) τ)
      (read : ∀ p i a, GhLarsonNamePair τ p i a → GhLarsonNamePair σ p i a) :
      M.MemberSubset τ σ := by
    intro p pt
    obtain ⟨q,v,i,a,pq,vi⟩ := l p pt
    obtain ⟨v',vi',p',pq',ps⟩ := read q i a ⟨v,vi,p,pq,pt⟩
    obtain rfl := J.unique vi' vi
    exact J.unique pq' pq ▸ ps
  exact Z.1.eq_of_same_members τ σ fun p =>
    ⟨sub l (fun q i a => (read q i a).mp) p,sub r (fun q i a => (read q i a).mpr) p⟩

set_option maxHeartbeats 2000000 in
set_predicate GhLarsonRawFields / ghLarsonRawFields_m (w R T H L F r X C U P Q B τ) in M using Z,J,Z.1 :=
  ⟪(∀ x, x ∈ X ↔ x ∈ R ∧ GhLarsonNodeSat(T,H,L,F,r,x)) ∧
    (∀ A, A ∈ C ↔ GhLarsonFamilyPart(w,X,T,H,L,F,A)) ∧
    (∀ p, p ∈ U ↔ ∃ A ∈ C, p ∈ A) ∧
    (∀ p, p ∈ P ↔ (∃ x, x ∈ p) ∧ Fi_finite_base_d(w,X,U,p)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,Q) ↔ p ∈ P ∧ q ∈ P ∧ p ⊆ q) ∧
    (∀ A D, rd_entry0_sat_l(A,D,B) ↔ A ∈ C ∧ GhLarsonPartitionRow(P,A,D)) ∧
    (∀ p i a, GhLarsonNamePair(τ,p,i,a) ↔ GhLarsonDecidesDigit(P,w,p,i,a)) ∧
    (∀ p ∈ Q, ∃ a b, kpair0_sat_l(p,a,b)) ∧ (∀ p ∈ B, ∃ a b, kpair0_sat_l(p,a,b)) ∧
    GhLarsonNiceShape(τ)⟫

theorem gh_larson_raw_fields_unique {w R T H L F r X C U P Q B τ X' C' U' P' Q' B' τ' : M.Domain}
    (l : GhLarsonRawFields Z w R T H L F r X C U P Q B τ)
    (rr : GhLarsonRawFields Z w R T H L F r X' C' U' P' Q' B' τ') :
    X=X' ∧ C=C' ∧ U=U' ∧ P=P' ∧ Q=Q' ∧ B=B' ∧ τ=τ' := by
  obtain ⟨lx,lc,lu,lp,lq,lb,ln,lqp,lbp,lshape⟩ := l
  obtain ⟨rx,rc,ru,rp,rq,rb,rn,rqp,rbp,rshape⟩ := rr
  obtain rfl := Z.1.eq_of_same_members X' X fun x => (rx x).trans (lx x).symm
  obtain rfl := Z.1.eq_of_same_members C' C fun c => (rc c).trans (lc c).symm
  obtain rfl := Z.1.eq_of_same_members U' U fun c => (ru c).trans (lu c).symm
  obtain rfl := Z.1.eq_of_same_members P' P fun p => (rp p).trans (lp p).symm
  have eqQ := (show M.IsSetRelation J Q from lqp).eq_of_pairMember_iff Z.1 rqp
    (fun p q => (lq p q).trans (rq p q).symm)
  have eqB := (show M.IsSetRelation J B from lbp).eq_of_pairMember_iff Z.1 rbp
    (fun p q => (lb p q).trans (rb p q).symm)
  exact ⟨rfl,rfl,rfl,rfl,eqQ,eqB,gh_larson_nice_eq Z lshape rshape
    (fun p i a => (ln p i a).trans (rn p i a).symm)⟩

/-- The chart constructed by the existing partition forcing, with its
order and name made into literal relations by Separation. -/
theorem gh_larson_raw_fields_exists {w R T H L F r κ : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) :
    ∃ X C U P Q B τ,
      GhLarsonRawFields Z w R T H L F r X C U P Q B τ ∧
      GhLarsonLocalFamily Z w X T H L F C ∧ GhLarsonPartitionForcing Z w X C U P Q B := by
  obtainₛ X,xx := ⟪x ∈ R | GhLarsonNodeSat(T,H,L,F,r,x)⟫ using J
  have realX x (h : M.mem x X) : Fn0_d w w x :=
    fn0_of_function_l K ((real.2 x).mp ((xx x).mp h).1)
  obtain ⟨C,U,P,Q₀,B,fam,code⟩ :=
    gh_larson_local_partition_code Z (H:=H) (L:=L) (F:=F) ord sub realX
  obtainₛ Q,qq,qr := ⟪p,q ∈ P | p ⊆ q⟫ using J
  obtain ⟨τ₀,name⟩ := gh_larson_local_name_exists Z P w
  obtainₛ τ,tt := ⟪p ∈ τ₀ | ∃ q i n m, kpair0_sat_l(p,q,i) ∧ kpair0_sat_l(i,n,m)⟫
  have read p i a : GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a := by
    refine (show GhLarsonNamePair τ p i a ↔ GhLarsonNamePair τ₀ p i a from ⟨?_,?_⟩).trans (name p i a)
    · rintro ⟨t,it,s,st,sτ⟩
      exact ⟨t,it,s,st,((tt s).mp sτ).1⟩
    · rintro ⟨t,it,s,st,sτ⟩
      exact ⟨t,it,s,st,(tt s).mpr ⟨sτ,p,t,i,a,st,it⟩⟩
  exact ⟨X,C,U,P,Q,B,τ,⟨xx,fam.family,code.generators,code.conditions,qr,code.row,read,qq.1,code.rowFn.1,
    fun p pt => ((tt p).mp pt).2⟩,fam,⟨code.generators,code.conditions,qr,code.rowFn,code.rowDomain,code.row⟩⟩

#print axioms gh_larson_raw_fields_exists
#print axioms gh_larson_raw_fields_unique
end UltimateL.Intro.RankMarker
