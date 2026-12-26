import UBBooleanCut
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Small forest copied to the actual ordinal address range. Relations
are assembled inside the object model, including all original finite
literal labels, not guessed from separate truth sets. -/
structure SmallBooleanCopy (μ U E N L R S f U' E' N' L' : M.Domain) : Prop where
  orig : M.MemberSubset S U
  closed : ∀ p, M.mem p S → ∀ q, M.mem q U → Rd_entry_d q p E → M.mem q S
  code : M.IsSetInjectionFromTo I f S μ
  carrier : ∀ u, M.mem u U' ↔ M.mem u μ ∧ ∃ p, M.mem p S ∧ Rd_entry_d p u f
  edge : ∀ u v, Rd_entry_d u v E' ↔ M.mem u U' ∧ M.mem v U' ∧
    ∃ p q, Rd_entry_d p u f ∧ Rd_entry_d q v f ∧ Rd_entry_d p q E
  neg : ∀ u, M.mem u N' ↔ M.mem u U' ∧ ∃ p, Rd_entry_d p u f ∧ M.mem p N
  label : ∀ u t, Rd_entry_d u t L' ↔ M.mem u U' ∧ M.mem t R ∧ ∃ p, Rd_entry_d p u f ∧ Rd_entry_d p t L
  edgeRel : M.IsSetRelation I E'
  labelRel : M.IsSetRelation I L'
  allLabels : ∀ p t, Rd_entry_d p t L → M.mem t R

include Z in
theorem small_boolean_copy_exists {μ U E N L R S f : M.Domain}
    (orig : M.MemberSubset S U)
    (closed : ∀ p, M.mem p S → ∀ q, M.mem q U → Rd_entry_d q p E → M.mem q S)
    (code : M.IsSetInjectionFromTo I f S μ)
    (labels : ∀ p t, Rd_entry_d p t L → M.mem t R) :
    ∃ U' E' N' L', SmallBooleanCopy Z μ U E N L R S f U' E' N' L' := by
  obtainₛ A,ar := ⟪u ∈ μ | ∃ p ∈ S, rd_entry0_sat_l(p,u,f)⟫
  obtainₛ X,xp := ⟪A × A⟫ using I
  obtainₛ B,br := ⟪z ∈ X | ∃ u ∈ A, ∃ v ∈ A, kpair0_sat_l(z,u,v) ∧
    ∃ p q, rd_entry0_sat_l(p,u,f) ∧ rd_entry0_sat_l(q,v,f) ∧ rd_entry0_sat_l(p,q,E)⟫
  obtainₛ C,cr := ⟪u ∈ A | ∃ p, rd_entry0_sat_l(p,u,f) ∧ p ∈ N⟫
  obtainₛ Y,yp := ⟪A × R⟫ using I
  obtainₛ D,dr := ⟪z ∈ Y | ∃ u ∈ A, ∃ t ∈ R, kpair0_sat_l(z,u,t) ∧
    ∃ p, rd_entry0_sat_l(p,u,f) ∧ rd_entry0_sat_l(p,t,L)⟫
  refine ⟨A,B,C,D,orig,closed,code,ar,?_,cr,?_,?_,?_,labels⟩
  · intro u v
    constructor
    · rintro ⟨z,uv,zb⟩
      obtain ⟨_,u',ua,v',va,pair,h⟩ := (br z).mp zb
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv pair
      exact ⟨ua,va,h⟩
    · rintro ⟨ua,va,h⟩
      obtain ⟨z,uv⟩ := I.total u v
      exact ⟨z,uv,(br z).mpr ⟨(xp z).mpr ⟨u,ua,v,va,uv⟩,u,ua,v,va,uv,h⟩⟩
  · intro u t
    constructor
    · rintro ⟨z,ut,zd⟩
      obtain ⟨_,u',ua,t',tr,pair,h⟩ := (dr z).mp zd
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ut pair
      exact ⟨ua,tr,h⟩
    · rintro ⟨ua,tr,h⟩
      obtain ⟨z,ut⟩ := I.total u t
      exact ⟨z,ut,(dr z).mpr ⟨(yp z).mpr ⟨u,ua,t,tr,ut⟩,u,ua,t,tr,ut,h⟩⟩
  · intro p pb
    obtain ⟨_,u,_,v,_,uv,_⟩ := (br p).mp pb
    exact ⟨u,v,uv⟩
  · intro p pd
    obtain ⟨_,u,_,t,_,ut,_⟩ := (dr p).mp pd
    exact ⟨u,t,ut⟩

include Z in
theorem small_boolean_copy_wf {μ U E N L R S f A B C D : M.Domain}
    (copy : SmallBooleanCopy Z μ U E N L R S f A B C D)
    (wf : Wf_rel_d U E) : Wf_rel_d A B := by
  intro Y ys ne
  obtainₛ X,xr := ⟪p ∈ S | ∃ u ∈ Y, rd_entry0_sat_l(p,u,f)⟫
  have neX : ∃ p, M.mem p X := by
    obtain ⟨u,uy⟩ := ne
    obtain ⟨_,p,ps,pu⟩ := (copy.carrier u).mp (ys u uy)
    exact ⟨p,(xr p).mpr ⟨ps,u,uy,pu⟩⟩
  obtain ⟨p,px,min⟩ := wf X (fun p px=>copy.orig p ((xr p).mp px).1) neX
  obtain ⟨_,u,uy,pu⟩ := (xr p).mp px
  refine ⟨u,uy,fun v vy vu =>?_⟩
  obtain ⟨_,_,q,r,qv,ru,qr⟩ := (copy.edge v u).mp vu
  obtain rfl := copy.code.2 r p u ru pu
  exact min q ((xr q).mpr ⟨copy.code.1.input_mem_of_pairMember qv,v,vy,qv⟩) qr

include Z in
theorem small_boolean_copy_truth {μ U E N L R S f A B C D x V : M.Domain}
    (copy : SmallBooleanCopy Z μ U E N L R S f A B C D)
    (sem : Bsem_d I U E N L x V) :
    ∃ W, Bsem_d I A B C D x W ∧
      ∀ p u, Rd_entry_d p u f → (M.mem u W ↔ M.mem p V) := by
  obtainₛ W,wr := ⟪u ∈ A | ∃ p ∈ V, rd_entry0_sat_l(p,u,f)⟫
  have related p u (pu : Rd_entry_d p u f) : M.mem u W ↔ M.mem p V := by
    refine (wr u).trans ?_
    exact ⟨fun ⟨_,q,qv,qu⟩=> (copy.code.2 q p u qu pu) ▸ qv,
      fun pv=>⟨(copy.carrier u).mpr ⟨copy.code.1.output_mem_of_pairMember pu,p,copy.code.1.input_mem_of_pairMember pu,pu⟩,p,pv,pu⟩⟩
  have ar p u (pu : Rd_entry_d p u f) : M.mem u A :=
    (copy.carrier u).mpr ⟨copy.code.1.output_mem_of_pairMember pu,p,copy.code.1.input_mem_of_pairMember pu,pu⟩
  have nr p u (pu : Rd_entry_d p u f) : M.mem u C ↔ M.mem p N := by
    refine (copy.neg u).trans ?_
    exact ⟨fun ⟨_,q,qu,qn⟩=> (copy.code.2 q p u qu pu) ▸ qn,
      fun pn=>⟨ar p u pu,p,pu,pn⟩⟩
  have lr p u t (pu : Rd_entry_d p u f) : Rd_entry_d u t D ↔ Rd_entry_d p t L := by
    refine (copy.label u t).trans ?_
    exact ⟨fun ⟨_,_,q,qu,qt⟩=>(copy.code.2 q p u qu pu) ▸ qt,
      fun pt=>⟨ar p u pu,copy.allLabels p t pt,p,pu,pt⟩⟩
  have child p u (pu : Rd_entry_d p u f) :
      (∃ q, M.mem q U ∧ Rd_entry_d q p E ∧ M.mem q V) ↔
      ∃ v, M.mem v A ∧ Rd_entry_d v u B ∧ M.mem v W := by
    constructor
    · rintro ⟨q,qu,qp,qv⟩
      have qs := copy.closed p (copy.code.1.input_mem_of_pairMember pu) q qu qp
      obtain ⟨v,_,qv'⟩ := copy.code.1.2.2 q qs
      exact ⟨v,ar q v qv',(copy.edge v u).mpr ⟨ar q v qv',ar p u pu,q,p,qv',pu,qp⟩,
        (related q v qv').mpr qv⟩
    · rintro ⟨v,va,vu,vw⟩
      obtain ⟨_,_,q,r,qv,ru,qr⟩ := (copy.edge v u).mp vu
      obtain rfl := copy.code.2 r p u ru pu
      exact ⟨q,copy.orig q (copy.code.1.input_mem_of_pairMember qv),qr,(related q v qv).mp vw⟩
  obtainₛ LT,lt := ⟪u ∈ A | Blit_d(D,x,u)⟫ using I
  obtainₛ UT,ut := ⟪u ∈ A | Buni_d(C,D,u)⟫ using I
  refine ⟨W,⟨LT,UT,lt,ut,fun u uw=>((wr u).mp uw).1,?_⟩,related⟩
  intro u ua
  obtain ⟨_,p,ps,pu⟩ := (copy.carrier u).mp ua
  have bl : Blit_d I L x p ↔ Blit_d I D x u :=
    ⟨fun ⟨t,pt,tx⟩=>⟨t,(lr p u t pu).mpr pt,tx⟩,fun ⟨t,ut,tx⟩=>⟨t,(lr p u t pu).mp ut,tx⟩⟩
  have un : Buni_d I N L p ↔ Buni_d I C D u := by
    exact and_congr (not_congr (nr p u pu).symm)
      (not_congr ⟨fun ⟨t,pt⟩=>⟨t,(lr p u t pu).mpr pt⟩,fun ⟨t,ut⟩=>⟨t,(lr p u t pu).mp ut⟩⟩)
  have vstep := bsem_node_l I sem (copy.orig p ps)
  refine ((related p u pu).trans (vstep.trans ?_))
  simp only [Br_step_d,lt u,ut u,ua,true_and]
  exact or_congr bl (or_congr (and_congr (nr p u pu).symm
    ⟨fun h v va vu vw=>by
      obtain ⟨q,qu,qp,qv⟩ := (child p u pu).mpr ⟨v,va,vu,vw⟩
      exact h ⟨q,qu,qp,qv⟩,
      fun h ⟨q,qu,qp,qv⟩=>by
        obtain ⟨v,va,vu,vw⟩ := (child p u pu).mp ⟨q,qu,qp,qv⟩
        exact h v va vu vw⟩) (and_congr un (child p u pu)))

#print axioms small_boolean_copy_wf
#print axioms small_boolean_copy_truth
end UltimateL.HODSeat.UBScaleSource
