import UltimateL_Woodin44CaseI
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.Model.Forcing.Order.ProductRight

/-! Finite simultaneous refinement for the actual Vopěnka product
generic construction. The finite index in this proof is the object's
internal finite set, not an external list or a metatheoretic iteration.
The test is upward-hitting, so the dense sets need not be open. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjRefines / ghCjRefines_m (X Q f g) in M :=
  ⟪∀ s ∈ X, ∀ a b, rd_entry0_sat_l(s,a,g) → rd_entry0_sat_l(s,b,f) → rd_entry0_sat_l(a,b,Q)⟫

set_predicate GhCjDemand / ghCjDemand_m (X D k) in M :=
  ⟪∃ s ∈ X, ∃ t ∈ X, ∃ A ∈ D, ∃ b,
    kpair0_sat_l(k,b,A) ∧ kpair0_sat_l(b,s,t) ∧ ¬ GhEqual(s,t)⟫

set_predicate GhCjHit / ghCjHit_m (Q f k) in M :=
  ⟪∃ s t A b, kpair0_sat_l(k,b,A) ∧ kpair0_sat_l(b,s,t) ∧
    ∃ i j a c, rd_entry0_sat_l(s,i,f) ∧ rd_entry0_sat_l(t,j,f) ∧
      ∃ p ∈ A, kpair0_sat_l(p,a,c) ∧ rd_entry0_sat_l(i,a,Q) ∧ rd_entry0_sat_l(j,c,Q)⟫

def GhCjPairDense (P Q A : M.Domain) : Prop :=
  ∀ i j, M.mem i P → M.mem j P → ∃ a c p,
    M.mem a P ∧ M.mem c P ∧ M.mem p A ∧ KPair_d M p a c ∧
      Rd_entry_d a i Q ∧ Rd_entry_d c j Q

theorem gh_cj_refine_trans {X P Q f g h : M.Domain}
    (ord : Cond_order_d M P Q P) (ff : Fn0_d X P f) (gg : Fn0_d X P g) (hh : Fn0_d X P h)
    (a : GhCjRefines X Q f g) (b : GhCjRefines X Q g h) :
    GhCjRefines X Q f h := by
  intro s sx u v su sv
  obtain ⟨q,qP,sq⟩ := gg.2.1 s sx
  exact ord.trans u q v (hh.bound_l su).2 qP (ff.bound_l sv).2
    (b s sx u q su sq) (a s sx q v sq sv)

include Z in
theorem gh_cj_hit_preserved {X P Q f g k D U : M.Domain}
    (ord : Cond_order_d M P Q P) (prod : M.IsCartesianProduct J U P P)
    (ff : Fn0_d X P f) (gg : Fn0_d X P g)
    (sub : ∀ A, M.mem A D → M.MemberSubset A U)
    (demand : GhCjDemand X D k) (r : GhCjRefines X Q f g) (hit : GhCjHit Q f k) :
    GhCjHit Q g k := by
  obtain ⟨s,sX,t,tX,A,AD,b,kb,bst,ne⟩ := demand
  obtain ⟨s',t',A',b',kb',bs't',i,j,a,c,si,tj,p,pA,pac,ia,jc⟩ := hit
  obtain ⟨rfl,rfl⟩ := J.injective kb kb'
  obtain ⟨rfl,rfl⟩ := J.injective bst bs't'
  obtain ⟨i',iP,si'⟩ := gg.2.1 s sX
  obtain ⟨j',jP,tj'⟩ := gg.2.1 t tX
  exact ⟨s,t,A,b,kb,bst,i',j',a,c,si',tj',p,pA,pac,
    ord.trans i' i a iP (ff.bound_l si).2 (by
      obtain ⟨u,up,v,_,pair⟩ := (prod p).mp (sub A AD p pA)
      exact (J.injective pac pair).1.symm ▸ up) (r s sX i' i si' si) ia,
    ord.trans j' j c jP (ff.bound_l tj).2 (by
      obtain ⟨u,_,v,vp,pair⟩ := (prod p).mp (sub A AD p pA)
      exact (J.injective pac pair).2.symm ▸ vp) (r t tX j' j tj' tj) jc⟩

include Z in
/-- Each individual pair demand can be met by simultaneous replacement
of two distinct actual values of the finite assignment. -/
theorem gh_cj_refine_one {X P Q f k D : M.Domain}
    (ord : Cond_order_d M P Q P)
    (ff : Fn0_d X P f) (dense : ∀ A, M.mem A D → GhCjPairDense (M:=M) P Q A)
    (demand : GhCjDemand X D k) :
    ∃ g, Fn0_d X P g ∧ GhCjRefines X Q f g ∧ GhCjHit Q g k := by
  obtain ⟨s,sX,t,tX,A,AD,b,kb,bst,ne⟩ := demand
  obtain ⟨i,iP,si⟩ := ff.2.1 s sX
  obtain ⟨j,jP,tj⟩ := ff.2.1 t tX
  obtain ⟨a,c,p,aP,cP,pA,pac,ai,cj⟩ := dense A AD i j iP jP
  obtainₛ (point) g,gf,read := ⟪r ∈ X ↦ v ∈ P |
    (GhEqual(r,s) ∧ GhEqual(v,a)) ∨ (GhEqual(r,t) ∧ GhEqual(v,c)) ∨
      (¬ GhEqual(r,s) ∧ ¬ GhEqual(r,t) ∧ rd_entry0_sat_l(r,v,f))⟫ using J
  case value =>
    intro r rX
    by_cases rs : r=s
    · refine ⟨a,aP,.inl ⟨rs,rfl⟩,?_⟩
      intro v h
      rcases h with ⟨_,eq⟩|⟨rt,_⟩|⟨no,_,_⟩
      · exact eq.symm
      · exact (ne (rs.symm.trans rt)).elim
      · exact (no rs).elim
    by_cases rt : r=t
    · refine ⟨c,cP,.inr (.inl ⟨rt,rfl⟩),?_⟩
      intro v h
      rcases h with ⟨rs',_⟩|⟨_,eq⟩|⟨_,no,_⟩
      · exact (rs rs').elim
      · exact eq.symm
      · exact (no rt).elim
    obtain ⟨q,qP,rq⟩ := ff.2.1 r rX
    refine ⟨q,qP,.inr (.inr ⟨rs,rt,rq⟩),?_⟩
    intro v h
    rcases h with ⟨rs',_⟩|⟨rt',_⟩|⟨_,_,rv⟩
    · exact (rs rs').elim
    · exact (rt rt').elim
    · exact (fn0_function_l K ff).1.2 _ _ _ rq rv
  refine ⟨g,fn0_of_function_l K gf,?_,?_⟩
  · intro r rX v u rv ru
    rcases (read r v).mp rv with ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rv'⟩⟩
    · exact (fn0_function_l K ff).1.2 _ _ _ si ru ▸ ai
    · exact (fn0_function_l K ff).1.2 _ _ _ tj ru ▸ cj
    · exact (fn0_function_l K ff).1.2 _ _ _ rv' ru ▸ ord.refl v (ff.bound_l rv').2
  · exact ⟨s,t,A,b,kb,bst,a,c,a,c,(read s a).mpr ⟨sX,.inl ⟨rfl,rfl⟩⟩,
      (read t c).mpr ⟨tX,.inr (.inl ⟨rfl,rfl⟩)⟩,p,pA,pac,ord.refl a aP,ord.refl c cP⟩

set_predicate GhCjFiniteRefinement / ghCjFiniteRefinement_m (X P Q D C) in M :=
  ⟪(∀ k ∈ C, GhCjDemand(X,D,k)) → ∀ f, Fn0_d(X,P,f) →
    ∃ g, Fn0_d(X,P,g) ∧ GhCjRefines(X,Q,f,g) ∧ ∀ k ∈ C, GhCjHit(Q,g,k)⟫

/-- All demands in one internally finite set are met together. The
induction itself is a first-order ZF finite-set schema instance. -/
theorem gh_cj_refine_finite {w X P Q D C U : M.Domain}
    (hw : M.IsOmega w) (ord : Cond_order_d M P Q P)
    (prod : M.IsCartesianProduct J U P P)
    (sub : ∀ A, M.mem A D → M.MemberSubset A U)
    (dense : ∀ A, M.mem A D → GhCjPairDense (M:=M) P Q A)
    (fin : Finite_d J w C) :
    GhCjFiniteRefinement X P Q D C := by
  let φ : UnarySchema 4 := ⟨closedₛ ghCjFiniteRefinement_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [D,Q,P,X].get i,fun _ => X⟩
  have read c : φ.denote ρ c ↔ GhCjFiniteRefinement X P Q D c := by
    simp only [φ,schema_eval,ghCjFiniteRefinement_sat_l Z.1]
    rfl
  apply (read C).mp (ZF.finite_ind_l J Z hw φ ρ ?_ ?_ C fin)
  · intro A empty
    apply (read A).mpr
    intro _ f ff
    refine ⟨f,ff,?_,fun k hk => (empty k hk).elim⟩
    intro s sx a b sa sb
    exact (fn0_function_l K ff).1.2 s a b sa sb ▸ ord.refl a (ff.bound_l sa).2
  · intro A k B _ ih insert
    apply (read B).mpr
    intro valid f ff
    have va : ∀ l, M.mem l A → GhCjDemand X D l :=
      fun l la => valid l ((insert l).mpr (.inl la))
    obtain ⟨g,gg,fg,hits⟩ := (read A).mp ih va f ff
    obtain ⟨h,hh,gh,hit⟩ := gh_cj_refine_one Z ord gg dense
      (valid k ((insert k).mpr (.inr rfl)))
    refine ⟨h,hh,gh_cj_refine_trans ord ff gg hh fg gh,fun l lb => ?_⟩
    rcases (insert l).mp lb with la|rfl
    · exact gh_cj_hit_preserved Z ord prod gg hh sub (va l la) gh (hits l la)
    · exact hit

#print axioms gh_cj_refine_finite
end UltimateL.Intro.RankMarker
