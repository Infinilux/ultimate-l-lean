import ColumnIndependentFilter
import YesMetaZFC.SetTheory.Pmax.Prep.MAIterand
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate DiffAt / diffAt_m (y z k) in M using Z.1 :=
  ⟪∃ a b,rd_entry0_sat_l(k,a,y) ∧ rd_entry0_sat_l(k,b,z) ∧ ¬ GhEqual(a,b)⟫

include Z in
theorem finite_real_separation_bound {w R P N : M.Domain} (real : Baire_d J w R)
    (pr : M.MemberSubset P R) (nr : M.MemberSubset N R) (pf : Finite_d J w P) (nf : Finite_d J w N)
    (disj : ∀ y,M.mem y P → ¬ M.mem y N) :
    ∃ m,M.mem m w ∧ ∀ y z,M.mem y P → M.mem z N → ∃ k,M.mem k m ∧ DiffAt (M:=M) y z k := by
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z J P N
  have yf := ZF.finite_product_l J Z real.1 pf nf prod
  obtainₛ (point) H,hf,hr := ⟪p ∈ Y ↦ k ∈ w | ∃ y ∈ P,∃ z ∈ N,kpair0_sat_l(p,y,z) ∧
    DiffAt(y,z,k) ∧ (∀ i ∈ k,¬ DiffAt(y,z,i))⟫ using J
  case value =>
    intro p py
    obtain ⟨y,yp,z,zn,pyz⟩ := (prod p).mp py
    have ne : y≠z := fun eq=>disj y yp (eq.symm ▸ zn)
    obtain ⟨k,_,_,kw,ky,kz,ne'⟩ := ds_differ_l J Z.1 ((real.2 y).mp (pr y yp)) ((real.2 z).mp (nr z zn)) ne
    obtainₛ D,dr := ⟪k ∈ w | DiffAt(y,z,k)⟫
    obtain ⟨m,md,min⟩ := KP.mem_minimal_exists_d K ⟨k,(dr k).mpr ⟨kw,_,_,ky,kz,ne'⟩⟩
    obtain ⟨mw,dm⟩ := (dr m).mp md
    have none i (im : M.mem i m) : ¬ DiffAt (M:=M) y z i :=
      fun h=>min i ((dr i).mpr ⟨(real.1.isOrdinal K).transitive m mw i im,h⟩) im
    refine ⟨m,mw,⟨y,yp,z,zn,pyz,dm,none⟩,?_⟩
    rintro n ⟨y',yp',z',zn',pyz',dn,nmin⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pyz pyz'
    have nw : M.mem n w := by
      obtain ⟨u,v,nu,nv,ne⟩ := dn
      exact ((real.2 y).mp (pr y yp)).input_mem_of_pairMember nu
    rcases KP.ordinal_trichotomy_l K ((real.1.isOrdinal K).mem mw)
      ((real.1.isOrdinal K).mem nw) with eq|lt|gt
    · exact eq
    · exact (nmin m lt dm).elim
    · exact (none n gt dn).elim
  obtain ⟨K',kr⟩ := ZF.exists_range_of_setFunction Z J hf.1 hf.2.1
  have ksub : M.MemberSubset K' w := fun k kk=>by obtain ⟨p,pk⟩ := (kr k).mp kk; exact hf.output_mem_of_pairMember pk
  have ff : M.IsSetFunctionFromTo J H Y K' := ⟨hf.1,hf.2.1,fun p py=>by
    obtain ⟨k,kw,pk⟩ := hf.2.2 p py
    exact ⟨k,(kr k).mpr ⟨p,pk⟩,pk⟩⟩
  have kfin := ZF.finite_image_l J Z real.1 yf ff (fun k kk=>by
    obtain ⟨p,pk⟩ := (kr k).mp kk; exact ⟨p,hf.input_mem_of_pairMember pk,pk⟩)
  obtain ⟨m,mw,bound⟩ : ∃ m,M.mem m w ∧ M.MemberSubset K' m := by
    by_cases ne : ∃ k,M.mem k K'
    · obtain ⟨a,ak,max⟩ := ZF.finite_max_l J Z real.1 (real.1.isOrdinal K) kfin ksub ne
      obtain ⟨m,ms,mw⟩ := real.1.1.2 a (ksub a ak)
      exact ⟨m,mw,fun k kk=>(ms k).mpr ((max k kk).imp id (fun eq=>by subst k; exact fun _=>Iff.rfl))⟩
    · obtain ⟨o,oe,ow⟩ := real.1.1.1
      exact ⟨o,ow,fun k kk=>(ne ⟨k,kk⟩).elim⟩
  refine ⟨m,mw,?_⟩
  intro y z yp zn
  obtain ⟨p,pair⟩ := J.total y z
  obtain ⟨k,kw,pk⟩ := hf.2.2 p ((prod p).mpr ⟨y,yp,z,zn,pair⟩)
  obtain ⟨_,y',yp',z',zn',pair',diff,least⟩ := (hr p k).mp pk
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact ⟨k,bound k ((kr k).mpr ⟨p,pk⟩),diff⟩


set_predicate PrefixTestHit / prefixTestHit_m (y a) in M :=
  ⟪∃ t ∈ a,t ⊆ y⟫

include Z in
theorem finite_prefix_test_independent {w R F X P N : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w F)
    (xset : ∀ a,M.mem a X ↔ M.MemberSubset a F ∧ Finite_d J w a)
    (pr : M.MemberSubset P R) (nr : M.MemberSubset N R) (pf : Finite_d J w P) (nf : Finite_d J w N)
    (disj : ∀ y,M.mem y P → ¬ M.mem y N) :
    ∃ a,M.mem a X ∧ (∀ y,M.mem y P → PrefixTestHit (M:=M) y a) ∧
      (∀ y,M.mem y N → ¬ PrefixTestHit (M:=M) y a) := by
  obtain ⟨m,mw,bound⟩ := finite_real_separation_bound Z real pr nr pf nf disj
  obtainₛ (point) H,hf,hr := ⟪y ∈ P ↦ t ∈ F | t ∈ F ∧ Fn0_d(m,w,t) ∧ t ⊆ y⟫ using J
  case total =>
    intro y yp
    obtain ⟨t,tf,tr,uni⟩ := ds_prefix_l J Z real.1 ((real.2 y).mp (pr y yp)) mw
    have tF := (space t).mpr ⟨m,mw,tf⟩
    exact ⟨t,tF,fn0_of_function_l K tf,(ds_restrict_iff_l J tf ((real.2 y).mp (pr y yp)).1).mp tr⟩
  case unique =>
    intro y yp t z h₁ h₂
    exact ((ds_restrict_iff_l J (fn0_function_l K h₁.2.1) ((real.2 y).mp (pr y yp)).1).mpr h₁.2.2).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K h₂.2.1) ((real.2 y).mp (pr y yp)).1).mpr h₂.2.2)
  obtain ⟨a,ar⟩ := ZF.exists_range_of_setFunction Z J hf.1 hf.2.1
  have Ha : M.IsSetFunctionFromTo J H P a := ⟨hf.1,hf.2.1,fun y yp=>by
    obtain ⟨t,tF,yt⟩ := hf.2.2 y yp
    exact ⟨t,(ar t).mpr ⟨y,yt⟩,yt⟩⟩
  have af : Finite_d J w a := ZF.finite_image_l J Z real.1 pf Ha (fun t ta=>by
    obtain ⟨y,yt⟩ := (ar t).mp ta; exact ⟨y,hf.input_mem_of_pairMember yt,yt⟩)
  have as : M.MemberSubset a F := fun t ta=>by obtain ⟨y,yt⟩ := (ar t).mp ta; exact hf.output_mem_of_pairMember yt
  refine ⟨a,(xset a).mpr ⟨as,af⟩,?_,?_⟩
  · intro y yp
    obtain ⟨t,ta,yt⟩ := Ha.2.2 y yp
    exact ⟨t,ta,((hr y t).mp yt).2.2.2⟩
  · intro z zn ⟨t,ta,tz⟩
    obtain ⟨y,yt⟩ := (ar t).mp ta
    obtain ⟨yp,_,tf,ty⟩ := (hr y t).mp yt
    obtain ⟨k,km,u,v,ku,kv,ne⟩ := bound y z yp zn
    obtain ⟨q,qw,kq⟩ := (fn0_function_l K tf).2.2 k km
    obtain ⟨p,pp,pt⟩ := kq
    have hy := ((real.2 y).mp (pr y yp)).1.2 k u q ku ⟨p,pp,ty p pt⟩
    have hz := ((real.2 z).mp (nr z zn)).1.2 k v q kv ⟨p,pp,tz p pt⟩
    exact ne (hy.trans hz.symm)

include Z in
theorem actual_prefix_tests {w R : M.Domain} (real : Baire_d J w R) :
    ∃ F X PiMap,Fseq_space_d J w w F ∧
      (∀ a,M.mem a X ↔ M.MemberSubset a F ∧ Finite_d J w a) ∧
      M.CardinalLessOrEqual J X w ∧
      (∀ y a,Rd_entry_d y a PiMap ↔ M.mem y R ∧ M.mem a X ∧ PrefixTestHit (M:=M) y a) ∧
      (∀ P N,M.MemberSubset P R → M.MemberSubset N R → Finite_d J w P → Finite_d J w N →
        (∀ y,M.mem y P → ¬ M.mem y N) → ∃ x,M.mem x X ∧
          (∀ y,M.mem y P → Rd_entry_d y x PiMap) ∧ (∀ y,M.mem y N → ¬ Rd_entry_d y x PiMap)) := by
  obtain ⟨F,space,ct⟩ := ZF.fseq_countable_space_l J Z real.1
    (ZF.exists_inclusionInjection Z J (fun _ h=>h))
  obtainₛ Y,pow := ⟪𝒫(F)⟫
  obtainₛ X,xr := ⟪a ∈ Y | finite_sat_l(w,a)⟫ using J
  have xset a : M.mem a X ↔ M.MemberSubset a F ∧ Finite_d J w a :=
    (xr a).trans (and_congr (pow a) Iff.rfl)
  have xc := Pmax.Prep.finite_subsets_card_le_l J Z real.1
    ⟨ZF.omega_cardinal_l J Z real.1,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩ ct
    (fun a ax=>(xset a).mp ax)
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J R X
  obtainₛ PiMap,pm := ⟪p ∈ P | ∃ y ∈ R,∃ a ∈ X,kpair0_sat_l(p,y,a) ∧ PrefixTestHit(y,a)⟫
  have pr y a : Rd_entry_d y a PiMap ↔ M.mem y R ∧ M.mem a X ∧ PrefixTestHit (M:=M) y a := by
    constructor
    · rintro ⟨p,pair,pp⟩
      obtain ⟨_,y',yr,a',ax,pair',hit⟩ := (pm p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨yr,ax,hit⟩
    · rintro ⟨yr,ax,hit⟩
      obtain ⟨p,pair⟩ := J.total y a
      exact ⟨p,pair,(pm p).mpr ⟨(prod p).mpr ⟨y,yr,a,ax,pair⟩,y,yr,a,ax,pair,hit⟩⟩
  refine ⟨F,X,PiMap,space,xset,xc,pr,?_⟩
  intro P N ps ns pf nf disj
  obtain ⟨a,ax,yes,no⟩ := finite_prefix_test_independent Z real space xset ps ns pf nf disj
  exact ⟨a,ax,fun y yp=>(pr y a).mpr ⟨ps y yp,ax,yes y yp⟩,
    fun y yn h=>no y yn ((pr y a).mp h).2.2⟩

#print axioms actual_prefix_tests
#print axioms finite_real_separation_bound
end UltimateL.RouteCol
