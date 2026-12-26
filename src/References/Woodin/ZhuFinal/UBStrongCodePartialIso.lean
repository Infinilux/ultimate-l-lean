import UBStrongCodeAtom
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

set_predicate VpEqTest / vpEqTest_m (p π d t) in M :=
  ⟪∃ n m,kpair0_sat_l(t,n,m) ∧ VpEqAgreement(p,π,d,n,m)⟫

set_predicate VpAtomTest / vpAtomTest_m (U G p π d t) in M :=
  ⟪∃ s k n m R,kpair0_sat_l(t,s,k) ∧ kpair0_sat_l(s,n,m) ∧
    rd_entry0_sat_l(k,R,G) ∧ VpAtomAgreement(U,R,p,π,d,n,m)⟫

/-- An entire internal omega-family of representatives evaluates
uniformly to an injective partial map. -/
theorem vp_simultaneous_eq {w D F V U X Q p π : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (pf : M.IsSetFunctionFromTo J p w X)
    (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A → ∀ n m,M.mem n w → M.mem m w →
      VpEqAgreement p π d n m := by
  obtain ⟨I,prod⟩ := KP.kprod_exists_l K w w
  obtain ⟨id,idf⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨e,ef⟩ := ZF.countable_product_l J Z hw ⟨id,idf.1⟩ ⟨id,idf.1⟩ prod
  obtain ⟨P,Pp⟩ := KP.kprod_exists_l K D I
  obtainₛ W,wl := ⟪a ∈ P | ∃ d t,kpair0_sat_l(a,d,t) ∧ VpEqTest(p,π,d,t)⟫
  have read d t (dd : M.mem d D) (tI : M.mem t I) :
      Rd_entry_d d t W ↔ VpEqTest p π d t := by
    constructor
    · rintro ⟨a,dt,aw⟩
      obtain ⟨_,b,s,bs,h⟩ := (wl a).mp aw
      obtain ⟨rfl,rfl⟩ := J.injective bs dt
      exact h
    · intro h
      obtain ⟨a,dt⟩ := J.total d t
      exact ⟨a,dt,(wl a).mpr ⟨(Pp a).mpr ⟨d,dd,t,tI,dt⟩,d,t,dt,h⟩⟩
  have large t (tI : M.mem t I) : ∃ A,M.mem A U ∧
      ∀ d,M.mem d A ↔ M.mem d D ∧ Rd_entry_d d t W := by
    obtain ⟨n,nw,m,mw,tp⟩ := (prod t).mp tI
    obtainₛ A,al := ⟪d ∈ D | VpEqAgreement(p,π,d,n,m)⟫
    refine ⟨A,vp_eq_agreement_large Z ultra secs pf πf classLaw nw mw al,
      fun d=>(al d).trans (and_congr_right fun dd=>?_ )⟩
    apply Iff.trans _ (read d t dd tI).symm
    exact ⟨fun h=>⟨n,m,tp,h⟩,fun ⟨n',m',pair,h⟩=>by obtain ⟨rfl,rfl⟩ := J.injective pair tp; exact h⟩
  obtain ⟨A,au,all⟩ := vp_countable_index_meet Z hw ultra cc ef large
  refine ⟨A,au,fun d da n m nw mw=>?_⟩
  obtain ⟨t,tp⟩ := J.total n m
  have tI := (prod t).mpr ⟨n,nw,m,mw,tp⟩
  obtain ⟨n',m',tp',h⟩ := (read d t (ultra.1.1 A au d da) tI).mp (all d da t tI)
  obtain ⟨rfl,rfl⟩ := J.injective tp' tp
  exact h

/-- One measure-one set works for every pair of representatives
and every member of an internally countable atomic signature. -/
theorem vp_simultaneous_atoms {w D F V U X Q p π C V₀ G : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (ct : M.CardinalLessOrEqual J C w) (Gf : M.IsSetFunctionFromTo J G C V₀) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A → ∀ n m k R,M.mem n w → M.mem m w →
      Rd_entry_d k R G → VpAtomAgreement U R p π d n m := by
  obtain ⟨I,prod⟩ := KP.kprod_exists_l K w w
  obtain ⟨id,idf⟩ := ZF.exists_identityBijection Z J w
  have cI := ZF.countable_product_l J Z hw ⟨id,idf.1⟩ ⟨id,idf.1⟩ prod
  obtain ⟨T,tp⟩ := KP.kprod_exists_l K I C
  obtain ⟨e,ef⟩ := ZF.countable_product_l J Z hw cI ct tp
  obtain ⟨P,Pp⟩ := KP.kprod_exists_l K D T
  obtainₛ W,wl := ⟪a ∈ P | ∃ d t,kpair0_sat_l(a,d,t) ∧ VpAtomTest(U,G,p,π,d,t)⟫
  have read d t (dd : M.mem d D) (tT : M.mem t T) :
      Rd_entry_d d t W ↔ VpAtomTest U G p π d t := by
    constructor
    · rintro ⟨a,dt,aw⟩
      obtain ⟨_,b,s,bs,h⟩ := (wl a).mp aw
      obtain ⟨rfl,rfl⟩ := J.injective bs dt
      exact h
    · intro h
      obtain ⟨a,dt⟩ := J.total d t
      exact ⟨a,dt,(wl a).mpr ⟨(Pp a).mpr ⟨d,dd,t,tT,dt⟩,d,t,dt,h⟩⟩
  have large t (tT : M.mem t T) : ∃ A,M.mem A U ∧
      ∀ d,M.mem d A ↔ M.mem d D ∧ Rd_entry_d d t W := by
    obtain ⟨s,sI,k,kC,tsk⟩ := (tp t).mp tT
    obtain ⟨n,nw,m,mw,snm⟩ := (prod s).mp sI
    obtain ⟨R,_,kr⟩ := Gf.2.2 k kC
    obtainₛ A,al := ⟪d ∈ D | VpAtomAgreement(U,R,p,π,d,n,m)⟫
    refine ⟨A,vp_atom_agreement_large Z ultra secs quo pf πf classLaw nw mw al,
      fun d=>(al d).trans (and_congr_right fun dd=>?_ )⟩
    apply Iff.trans _ (read d t dd tT).symm
    constructor
    · intro h
      exact ⟨s,k,n,m,R,tsk,snm,kr,h⟩
    · rintro ⟨s',k',n',m',R',tsk',snm',kr',h⟩
      obtain ⟨rfl,rfl⟩ := J.injective tsk' tsk
      obtain ⟨rfl,rfl⟩ := J.injective snm' snm
      exact Gf.1.2 _ R' R kr' kr ▸ h
  obtain ⟨A,au,all⟩ := vp_countable_index_meet Z hw ultra cc ef large
  refine ⟨A,au,fun d da n m k R nw mw kr=>?_⟩
  obtain ⟨s,snm⟩ := J.total n m
  have sI := (prod s).mpr ⟨n,nw,m,mw,snm⟩
  obtain ⟨t,tsk⟩ := J.total s k
  have tT := (tp t).mpr ⟨s,sI,k,Gf.input_mem_of_pairMember kr,tsk⟩
  obtain ⟨s',k',n',m',R',tsk',snm',kr',h⟩ :=
    (read d t (ultra.1.1 A au d da) tT).mp (all d da t tT)
  obtain ⟨rfl,rfl⟩ := J.injective tsk' tsk
  obtain ⟨rfl,rfl⟩ := J.injective snm' snm
  exact Gf.1.2 _ R' R kr' kr ▸ h

#print axioms vp_simultaneous_eq
#print axioms vp_simultaneous_atoms
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
