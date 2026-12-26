import UBVopenkaRelativeCodeGraph
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

/-- An actual ternary relation R(d,i,j), with pair-coded final two
coordinates, and its binary lift to the ordinal section quotient. -/
set_predicate VpHere / vpHere_m (R d i j) in M :=
  ⟪∃ p,kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(d,p,R)⟫
set_predicate VpLift / vpLift_m (U R f g) in M :=
  ⟪∃ A ∈ U,∀ d ∈ A,∃ i j,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,j,g) ∧ VpHere(R,d,i,j)⟫
set_predicate VpClassLift / vpClassLift_m (U R q r) in M :=
  ⟪∃ f ∈ q,∃ g ∈ r,VpLift(U,R,f,g)⟫

theorem vp_lift_left {D U R f f' g : M.Domain} (filter : IsFilter_d (ℳ:=M) D U)
    (ff : M.IsSetFunction J f) (eq : RelEq U f f') (lift : VpLift U R f g) :
    VpLift U R f' g := by
  obtain ⟨A,au,ar⟩ := eq
  obtain ⟨B,bu,br⟩ := lift
  obtain ⟨C,cu,ca,cb⟩ := filter.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc=>?_⟩
  obtain ⟨i,di,di'⟩ := ar d (ca d dc)
  obtain ⟨j,k,dj,dk,rel⟩ := br d (cb d dc)
  exact ⟨i,k,di',dk,ff.2 d j i dj di ▸ rel⟩

theorem vp_lift_right {D U R f g g' : M.Domain} (filter : IsFilter_d (ℳ:=M) D U)
    (gg : M.IsSetFunction J g) (eq : RelEq U g g') (lift : VpLift U R f g) :
    VpLift U R f g' := by
  obtain ⟨A,au,ar⟩ := eq
  obtain ⟨B,bu,br⟩ := lift
  obtain ⟨C,cu,ca,cb⟩ := filter.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc=>?_⟩
  obtain ⟨i,di,di'⟩ := ar d (ca d dc)
  obtain ⟨j,k,dj,dk,rel⟩ := br d (cb d dc)
  exact ⟨j,i,dj,di',gg.2 d k i dk di ▸ rel⟩

include Z in
theorem vp_class_lift_read {D F V U X Q R q r f g : M.Domain}
    (filter : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q) (qq : M.mem q Q) (rq : M.mem r Q)
    (fq : M.mem f q) (gr : M.mem g r) :
    VpClassLift U R q r ↔ VpLift U R f g := by
  constructor
  · rintro ⟨f',fq',g',gr',h⟩
    obtain ⟨fx,fc⟩ := class_rebase Z filter secs quo qq fq'
    obtain ⟨gx,gc⟩ := class_rebase Z filter secs quo rq gr'
    exact vp_lift_right Z filter (fn0_function_l K ((secs g').mp gx).1).1
      ((gc g).mp gr).2 (vp_lift_left Z filter (fn0_function_l K ((secs f').mp fx).1).1
        ((fc f).mp fq).2 h)
  · exact fun h=>⟨f,fq,g,gr,h⟩

set_predicate VpProjLift / vpProjLift_m (U F R f) in M :=
  ⟪∃ A ∈ U,∀ d ∈ A,∃ a i j,rd_entry0_sat_l(d,a,F) ∧ rd_entry0_sat_l(d,i,f) ∧
    j ∈ a ∧ VpHere(R,d,i,j)⟫

/-- Existential ordinal witness in the quotient: choose the least
local ordinal witness (with one fixed default) by actual replacement.
This is the finite-relational Loś step; no representative selector. -/
theorem vp_lift_exists {D F V U X R f B z : M.Domain}
    (filter : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (ff : M.IsSetFunctionFromTo J F D B) (range : M.IsUnionOf V B)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z a)
    (fx : M.mem f X) :
    VpProjLift U F R f ↔ ∃ g,M.mem g X ∧ VpLift U R f g := by
  have gf := fn0_function_l K ((secs f).mp fx).1
  constructor
  · rintro ⟨A,au,hit⟩
    obtainₛ E,elaw := ⟪d ∈ D | ∃ a i j,rd_entry0_sat_l(d,a,F) ∧ rd_entry0_sat_l(d,i,f) ∧
      j ∈ a ∧ VpHere(R,d,i,j)⟫
    obtainₛ (point) g,gfn,read := ⟪d ∈ D ↦ j ∈ V |
      ∃ a i,rd_entry0_sat_l(d,a,F) ∧ rd_entry0_sat_l(d,i,f) ∧ j ∈ a ∧
      ((d ∈ E ∧ VpHere(R,d,i,j) ∧ ∀ k ∈ j,¬ VpHere(R,d,i,k)) ∨ (d ∉ E ∧ j=z))⟫ using J
    case value =>
      intro d dd
      obtain ⟨a,aB,da⟩ := ff.2.2 d dd
      obtain ⟨i,_,di⟩ := gf.2.2 d dd
      by_cases de : M.mem d E
      · obtain ⟨_,a',i',j,da',di',ja',rel⟩ := (elaw d).mp de
        have ea : a'=a := ff.1.2 d a' a da' da
        subst a'
        have ei : i'=i := gf.1.2 d i' i di' di
        subst i'
        obtainₛ W,law := ⟪k ∈ a | VpHere(R,d,i,k)⟫
        obtain ⟨k,kw,min⟩ := KP.mem_minimal_exists_d K (show ∃ k,M.mem k W from ⟨j,(law j).mpr ⟨ja',rel⟩⟩)
        have ka := ((law k).mp kw).1
        have kr := ((law k).mp kw).2
        have least : ∀ u,M.mem u k → ¬ VpHere R d i u := fun u uk ur =>
          min u ((law u).mpr ⟨(ford d a da).transitive k ka u uk,ur⟩) uk
        refine ⟨k,(range k).mpr ⟨a,aB,ka⟩,⟨a,i,da,di,ka,.inl ⟨de,kr,least⟩⟩,?_⟩
        rintro v ⟨a',i',da',di',va',h⟩
        have ea : a'=a := ff.1.2 d a' a da' da
        subst a'
        have ei : i'=i := gf.1.2 d i' i di' di
        subst i'
        rcases h with ⟨_,vr,vl⟩|⟨nd,_⟩
        · rcases KP.ordinal_trichotomy_l K ((ford d a da).mem va') ((ford d a da).mem ka) with eq|lt|gt
          · exact eq.symm
          · exact (least v lt vr).elim
          · exact (vl k gt kr).elim
        · exact (nd de).elim
      · have za := zero d a da
        refine ⟨z,(range z).mpr ⟨a,aB,za⟩,⟨a,i,da,di,za,.inr ⟨de,rfl⟩⟩,?_⟩
        rintro v ⟨a',i',da',di',va',h⟩
        exact h.elim (fun h => (de h.1).elim) (fun h=>h.2.symm)
    have gsec : M.mem g X := (secs g).mpr ⟨fn0_of_function_l K gfn,fun d a v da dv=>by
      obtain ⟨_,a',i,da',di,va',_⟩ := (read d v).mp dv
      exact ff.1.2 d a' a da' da ▸ va'⟩
    refine ⟨g,gsec,A,au,fun d ad=>?_⟩
    have dd := filter.1 A au d ad
    obtain ⟨v,_,dv⟩ := gfn.2.2 d dd
    obtain ⟨_,a,i,da,di,va,h⟩ := (read d v).mp dv
    have de : M.mem d E := (elaw d).mpr ⟨dd,hit d ad⟩
    exact h.elim (fun h=>⟨i,v,di,dv,h.2.1⟩) (fun h=>(h.1 de).elim)
  · rintro ⟨g,gx,A,au,h⟩
    refine ⟨A,au,fun d dd=>?_⟩
    obtain ⟨i,j,di,dj,rel⟩ := h d dd
    obtain ⟨a,_,da⟩ := ff.2.2 d (filter.1 A au d dd)
    exact ⟨a,i,j,da,di,((secs g).mp gx).2 d a j da dj,rel⟩

#print axioms vp_class_lift_read
#print axioms vp_lift_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
