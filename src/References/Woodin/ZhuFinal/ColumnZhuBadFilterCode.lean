import ColumnZhuCaptureCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- A literal subset of an old enumerated small poset is encoded by a
single real relation inside the evaluated high rank. -/
theorem zhu_bad_filter_code {U w Q G f : M.Domain}
    (ut : M.TransitiveSet U) (un : Nonempty {x // M.mem x U})
    (CU : (rt_model_l U un).Models ZFC)
    (wu : M.mem w U) (qu : M.mem Q U) (gu : M.mem G U) (fu : M.mem f U)
    (sur : M.IsSetFunctionFromTo I f w Q) (onto : M.IsSetSurjectiveOnto I f w Q)
    (_sub : M.MemberSubset G Q) :
    ∃ r,M.mem r U∧ZhuNatRelation w r∧
      ∀p,M.mem p Q→(M.mem p G↔∃n,M.mem n w∧Rd_entry_d n p f∧Rd_entry_d n n r) := by
  let N := rt_model_l U un
  let NZ := ZFC.models_zf_l CU
  let J := kp_pair_l (ZF.modelsKP NZ)
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have full : ∀a z,M.mem z (i a)↔∃b,N.mem b a∧i b=z := fun a z=>⟨
    fun hz=>⟨⟨z,ut _ a.property _ hz⟩,hz,rfl⟩,
    by rintro ⟨b,h,rfl⟩;exact h⟩
  let ω : N.Domain := ⟨w,wu⟩
  let q : N.Domain := ⟨Q,qu⟩
  let g : N.Domain := ⟨G,gu⟩
  let h : N.Domain := ⟨f,fu⟩
  have entry := image_entry_iff_l i ii full (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct NZ J ω ω
  obtainₛ r,rr := ⟪a ∈ P | ∃n∈ω, kpair0_sat_l(a,n,n)∧∃p∈q,rd_entry0_sat_l(n,p,h)∧p∈g⟫ using J
  have read (n:N.Domain) (nw:N.mem n ω) : Rd_entry_d n n r↔∃p,N.mem p q∧Rd_entry_d n p h∧N.mem p g := by
    constructor
    · rintro ⟨a,ap,ar⟩
      obtain ⟨_,m,_,mm,p,pq,mp,pg⟩ := (rr a).mp ar
      obtain ⟨rfl,_⟩ := kpair_injective_l N ap mm
      exact ⟨p,pq,mp,pg⟩
    · rintro ⟨p,pq,np,pg⟩
      obtain ⟨a,ap⟩ := J.total n n
      exact ⟨a,ap,(rr a).mpr ⟨(pr a).mpr ⟨n,nw,n,nw,ap⟩,n,nw,ap,p,pq,np,pg⟩⟩
  refine ⟨r.val,r.property,?_,?_⟩
  · intro a ar
    let b : N.Domain := ⟨a,ut _ r.property _ ar⟩
    obtain ⟨_,n,nw,nn,_⟩ := (rr b).mp ar
    exact ⟨n.val,nw,n.val,nw,image_kpair_l i full nn⟩
  · intro p pq
    constructor
    · intro pg
      obtain ⟨n,nw,np⟩ := onto p pq
      let n0 : N.Domain := ⟨n,ut _ wu _ nw⟩
      let p0 : N.Domain := ⟨p,ut _ qu _ pq⟩
      have nd := (read n0 nw).mpr ⟨p0,pq,(entry n0 p0 h).mpr np,pg⟩
      exact ⟨n,nw,np,(entry n0 n0 r).mp nd⟩
    · rintro ⟨n,nw,np,nd⟩
      let n0 : N.Domain := ⟨n,ut _ wu _ nw⟩
      obtain ⟨p0,p0q,np0,p0g⟩ := (read n0 nw).mp ((entry n0 n0 r).mpr nd)
      exact (sur.1.2 n p p0.val np ((entry n0 p0 h).mp np0)).symm ▸ p0g

include CM in
/-- Decode the same filter in any genuine transitive ZF carrier
containing the old enumeration and the literal real relation. -/
theorem zhu_bad_filter_from_code {Y w Q G f r : M.Domain}
    (yt : M.TransitiveSet Y) (yn : Nonempty {x // M.mem x Y})
    (CY : (rt_model_l Y yn).Models ZF)
    (wy : M.mem w Y) (qy : M.mem Q Y) (fy : M.mem f Y) (ry : M.mem r Y)
    (sub : M.MemberSubset G Q)
    (read : ∀p,M.mem p Q→(M.mem p G↔∃n,M.mem n w∧Rd_entry_d n p f∧Rd_entry_d n n r)) :
    M.mem G Y := by
  let N := rt_model_l Y yn
  let J := kp_pair_l (ZF.modelsKP CY)
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have full : ∀a z,M.mem z (i a)↔∃b,N.mem b a∧i b=z := fun a z=>⟨
    fun hz=>⟨⟨z,yt _ a.property _ hz⟩,hz,rfl⟩,
    by rintro ⟨b,h,rfl⟩;exact h⟩
  let ω : N.Domain := ⟨w,wy⟩
  let q : N.Domain := ⟨Q,qy⟩
  let h : N.Domain := ⟨f,fy⟩
  let c : N.Domain := ⟨r,ry⟩
  have entry := image_entry_iff_l i ii full (KP.exists_pair (ZF.modelsKP CY)) Z.1
  obtainₛ G',gr := ⟪p ∈ q | ∃n∈ω,rd_entry0_sat_l(n,p,h)∧rd_entry0_sat_l(n,n,c)⟫ using J
  have eq : G'.val=G := Z.1.eq_of_same_members _ _ fun p=>by
    constructor
    · intro pg
      let p0 : N.Domain := ⟨p,yt _ G'.property _ pg⟩
      obtain ⟨pq,n,nw,np,nd⟩ := (gr p0).mp pg
      exact (read p pq).mpr ⟨n.val,nw,(entry n p0 h).mp np,(entry n n c).mp nd⟩
    · intro pg
      let p0 : N.Domain := ⟨p,yt _ qy _ (sub _ pg)⟩
      obtain ⟨n,nw,np,nd⟩ := (read p (sub _ pg)).mp pg
      let n0 : N.Domain := ⟨n,yt _ wy _ nw⟩
      exact (gr p0).mpr ⟨sub _ pg,n0,nw,(entry n0 p0 h).mpr np,(entry n0 n0 c).mpr nd⟩
  exact eq ▸ G'.property

#print axioms zhu_bad_filter_code
#print axioms zhu_bad_filter_from_code
end UltimateL.RouteCol
