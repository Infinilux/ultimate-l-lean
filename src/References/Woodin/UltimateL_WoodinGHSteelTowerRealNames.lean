import UltimateL_WoodinWeakPair
import YesMetaZFC.SetTheory.Stationary.CountableRealNames
import YesMetaZFC.SetTheory.InaccessibleEnumeration

/-! One δ-sized family of ground name codes covers all reals in every
generic extension by the actual countable stationary tower at δ. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u
variable {M : Structure.{u}}
section Name
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SteelCodeNameRow / steelCodeNameRow_m (w P a d f v) in M using Z, Z.1, I
    satisfies steelCodeNameRow_sat_l :=
  ⟪∃ i ∈ w, ∃ j ∈ w, ∃ z t c,
    kpair0_sat_l(z,i,j) ∧ check_sat_l(a,z,t) ∧ c ∈ P ∧ kpair0_sat_l(v,t,c) ∧
      ct_real_dec_native_sat_l(a,d,f,i,j,c)⟫

set_predicate SteelCodeName / steelCodeName_m (w P a d f τ) in M using Z, Z.1, I
    satisfies steelCodeName_sat_l :=
  ⟪∀ v, v ∈ τ ↔ steelCodeNameRow_sat_l(w,P,a,d,f,v)⟫

include Z in
theorem steel_code_name_exists {w P a d f D : M.Domain} (ap : M.mem a P)
    (prod : M.IsCartesianProduct I D w w) :
    ∃ τ, SteelCodeName Z w P a d f τ ∧ Ck_bound_d P a D τ := by
  obtain ⟨b,cb,_,_⟩ := zf_check_l M Z ap D
  obtain ⟨S,dom⟩ := entry_domain_l M Z b
  obtainₛ B,box := ⟪S × P⟫ using I
  obtainₛ τ,read := ⟪v ∈ B | steelCodeNameRow_sat_l(w,P,a,d,f,v)⟫
  have law v : SteelCodeNameRow Z w P a d f v → M.mem v B := by
    rintro ⟨i,hi,j,hj,z,t,c,pair,check,cp,vt,_⟩
    obtain ⟨p,pr⟩ := I.total t a
    have dz := (prod z).mpr ⟨i,hi,j,hj,pair⟩
    have mem := (check_mem_l M Z.1 (check_ind_l M Z) cb p).mpr ⟨z,t,dz,check,pr⟩
    exact (box v).mpr ⟨t,(dom t).mpr ⟨a,p,pr,mem⟩,c,cp,vt⟩
  have eq v : M.mem v τ ↔ SteelCodeNameRow Z w P a d f v :=
    (read v).trans ⟨And.right,fun h => ⟨law v h,h⟩⟩
  refine ⟨τ,eq,?_⟩
  intro v hv
  obtain ⟨i,hi,j,hj,z,t,c,pair,check,cp,vt,_⟩ := (eq v).mp hv
  exact ⟨t,c,z,vt,cp,(prod z).mpr ⟨i,hi,j,hj,pair⟩,check⟩

include Z in
theorem steel_code_name_unique {w P a d f τ υ : M.Domain}
    (s : SteelCodeName Z w P a d f τ) (t : SteelCodeName Z w P a d f υ) : τ = υ :=
  Z.1.eq_of_same_members _ _ (fun x => (s x).trans (t x).symm)

end Name

section Pool
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate SteelNameIndex / steelNameIndex_m (a d f P V k) in M using Z.1, I satisfies steelNameIndex_sat_l :=
  ⟪a ∈ P ∧ d ∈ V ∧ f ∈ V ∧ ∃ t, kpair0_sat_l(t,d,f) ∧ kpair0_sat_l(k,a,t)⟫

set_predicate SteelIndexName / steelIndexName_m (w P V k τ) in M using Z, Z.1, I :=
  ⟪∃ a d f, steelNameIndex_sat_l(a,d,f,P,V,k) ∧ steelCodeName_sat_l(w,P,a,d,f,τ)⟫

include C in
private theorem steel_index_name_unique {w P V k τ υ : M.Domain}
    (s : SteelIndexName C w P V k τ) (t : SteelIndexName C w P V k υ) : τ = υ := by
  obtain ⟨a,d,f,⟨_,_,_,p,pr,q⟩,st⟩ := s
  obtain ⟨b,e,g,⟨_,_,_,p',pr',q'⟩,tu⟩ := t
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M q q'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
  exact steel_code_name_unique Z st tu

include C in
theorem steel_code_name_pool {w δ V P : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P) :
    ∃ D A, M.IsCartesianProduct I D w w ∧ M.CardinalLessOrEqual I A δ ∧
      ∀ τ, M.mem τ A ↔ ∃ a d f, M.mem a P ∧ M.mem d V ∧ M.mem f V ∧
        SteelCodeName Z w P a d f τ := by
  obtain ⟨w',_,ow,wδ,reg,strong,_,_⟩ := wd
  have same := ow.eq_l Z.1 hw
  subst w'
  obtain ⟨b,bf⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ b',bb := ⟪invₛ(b)⟫ via bf
  have size : M.CardinalLessOrEqual I V δ := ⟨b',bb.1⟩
  have inf : M.IsInfiniteCardinal I w δ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wδ)⟩
  obtainₛ D,prod := ⟪w × w⟫ using I
  obtainₛ VV,vv := ⟪V × V⟫ using I
  obtainₛ B,bb' := ⟪P × VV⟫ using I
  have pv : M.MemberSubset P V := fun a ha => ((car a).mp ha).1.1
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I pv
  have ps := ZF.exists_compositionInjection Z I ff bb.1
  have vvs := ZF.infinite_product_l I Z hw inf size size vv
  have bs := ZF.infinite_product_l I Z hw inf ps vvs bb'
  let φ : BinarySchema 3 := ⟨closedₛ steelIndexName_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,P,V].get i,fun _ => w⟩
  have read k τ : φ.denote ρ k τ ↔ SteelIndexName C w P V k τ := by
    simp only [φ,schema_eval]
    rw [steelIndexName_sat_l C] <;> first | rfl | exact C
  have total k (kb : M.mem k B) : ∃ τ, φ.denote ρ k τ := by
    obtain ⟨a,ap,t,tV,ak⟩ := (bb' k).mp kb
    obtain ⟨d,dv,f,fv,dt⟩ := (vv t).mp tV
    obtain ⟨τ,l,_⟩ := steel_code_name_exists Z (d:=d) (f:=f) ap prod
    exact ⟨τ,(read _ _).mpr ⟨a,d,f,⟨ap,dv,fv,t,dt,ak⟩,l⟩⟩
  have unique k (_ : M.mem k B) τ υ (h : φ.denote ρ k τ) (j : φ.denote ρ k υ) : τ = υ :=
    steel_index_name_unique C ((read _ _).mp h) ((read _ _).mp j)
  obtain ⟨A₀,col⟩ := ZF.collection_exists_d Z φ ρ B total
  obtain ⟨g,fg,gg⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unique (target:=A₀)
    (fun k y kb ky => by obtain ⟨z,zA,kz⟩ := col k kb; exact (unique k kb y z ky kz).symm ▸ zA)
  obtainₛ A,ran := ⟪ranₛ(g)⟫ using I
  have ff' : M.IsSetFunctionFromTo I g B A :=
    ⟨fg.1,fg.2.1,fun k kb => by
      obtain ⟨τ,_,kt⟩ := fg.2.2 k kb
      exact ⟨τ,(ran τ).mpr ⟨k,kt⟩,kt⟩⟩
  have surj := ZFC.surjection_bound_l I C ff' (fun τ ta => by
    obtain ⟨k,kt⟩ := (ran τ).mp ta
    exact ⟨k,fg.input_mem_of_pairMember kt,kt⟩)
  refine ⟨D,A,prod,?_,fun τ => (ran τ).trans ⟨?_,?_⟩⟩
  · obtain ⟨h,hi⟩ := surj
    obtain ⟨j,ji⟩ := bs
    exact ZF.exists_compositionInjection Z I hi ji
  · rintro ⟨k,kτ⟩
    obtain ⟨a,d,f,⟨ap,dv,fv,_,_,_⟩,l⟩ := (read _ _).mp ((gg _ _).mp kτ).2
    exact ⟨a,d,f,ap,dv,fv,l⟩
  · rintro ⟨a,d,f,ap,dv,fv,l⟩
    obtain ⟨t,dt⟩ := I.total d f
    obtain ⟨k,ak⟩ := I.total a t
    exact ⟨k,(gg _ _).mpr ⟨(bb' k).mpr ⟨a,ap,t,(vv t).mpr ⟨d,dv,f,fv,dt⟩,ak⟩,
      (read _ _).mpr ⟨a,d,f,⟨ap,dv,fv,t,dt,ak⟩,l⟩⟩⟩

end Pool

section Coverage
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P G) (hw : M.IsOmega w) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
local_alias "E" => extension_l M Z P U P G
local_alias "O" => ct_order_l Z car order
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include C order g hw rank car in
/-- Value readback from a certified row determines the *literal* real.
Only ground bounded digits, and not names for their coordinates, are moved. -/
theorem steel_tower_code_name_value (wd : Woodin_d I δ)
    {D A : M.Domain} (dp : M.IsCartesianProduct I D w w)
    (pool : ∀ τ, M.mem τ A ↔ ∃ a d f, M.mem a P ∧ M.mem d V ∧ M.mem f V ∧
      SteelCodeName Z w P a d f τ)
    (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
    {x : E.Domain} (fx : Fn0_d (e.map w) (e.map w) x) :
    ∃ τ, M.mem τ A ∧ Name_d M P τ ∧ Qval_d M P U P G τ x := by
  have wd' := wd
  obtain ⟨w',_,hw',wδ,regular,_,_,_⟩ := wd'
  have eq := hw'.eq_l Z.1 hw
  subst w'
  obtain ⟨B,r,bs,fg,rows⟩ := ct_named_rows_l C hw wd rank car order g
    e.map e.inj e.full ground fx
  have ra := ((car r.condition).mp (g.proper _ r.generic).1).1
  obtain ⟨α,W,aδ,rW,aW⟩ :=
    (ZF.v_limit_mem_l I Z rank regular.isLimitOrdinal.2.2 r.condition).mp ra.1
  have dV : M.mem r.support V := v_subset_mem_l I rank (ZF.v_mem_l I Z rW rank aδ)
    (fun y hy => by
      obtain ⟨z,za,yz⟩ := (r.union y).mp hy
      exact (v_transitive_l I rW) z ((v_transitive_l I rW) r.condition aW z za) y yz)
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have Bv := ZF.v_function_space_mem_l I Z rank regular.isLimitOrdinal wV
    (fun _ h => h) bs
  obtain ⟨X,hX,ac,bc⟩ := v_joint_bound_l I rank ra.1 Bv
  have fV := v_relation_mem_l I rank regular.isLimitOrdinal hX (F:=r.graph)
    (fun p hp => by
      obtain ⟨y,z,pz⟩ := fg.1.1 p hp
      have yz : M.PairMember I y z r.graph := ⟨p,pz,hp⟩
      exact ⟨y,ac _ (fg.input_mem_of_pairMember yz),z,bc _ (fg.output_mem_of_pairMember yz),pz⟩)
  have ap := (g.proper _ r.generic).1
  obtain ⟨τ,code,bound⟩ := steel_code_name_exists Z (d:=r.support) (f:=r.graph) ap dp
  have name := bound.name_l Z ap
  obtain ⟨v,val⟩ := name_value_l (R:=U) (z:=P) (U:=G) name
  obtain ⟨k,ck,kfull,ki⟩ := check_map_l O Z g r.generic
  have ke : k = e.map := funext fun a =>
    (gval_check_map_l O Z g r.generic k ck a (e.map a)).mp (ground a)
  subst k
  have vals := bound.value_l Z O g e.map ck val

  have decide i j (c : M.Domain) (gc : G c) (dec : Ct_real_dec_d I r i j c)
      (iw : M.mem i w) : Rd_entry_d (e.map i) (e.map j) x := by
    obtain ⟨v,vw,iv⟩ := fx.2.1 _ (e.mem.mpr iw)
    obtain ⟨u,uw,rfl⟩ := (e.full _ _).mp vw
    obtain ⟨b,gb,br,read⟩ := rows i u iv
    obtain ⟨q,gq,qb,qc⟩ := ft_generic_common_l order g gb gc
    have points : ∃ z, M.mem z q := by
      obtain ⟨_,_,_,_,stat⟩ := ((car q).mp (g.proper q gq).1).1
      exact stat.2.2.1
    obtain ⟨z,zq⟩ := points
    obtain ⟨Q,qu⟩ := KP.exists_union K q
    obtain ⟨B,bu⟩ := KP.exists_union K b
    obtain ⟨D,du⟩ := KP.exists_union K c
    have aB := (ft_le_read_l Z.1 bu r.union br).1
    have aD := (ft_le_read_l Z.1 du r.union dec.1).1
    obtain ⟨z₀,zc,trc⟩ := (ft_le_read_l Z.1 qu du qc).2 z zq
    obtain ⟨z₁,zb,trb⟩ := (ft_le_read_l Z.1 qu bu qb).2 z zq
    obtain ⟨h,hf,hij⟩ := dec.2 z₀ zc
    obtain ⟨l,lf,liu⟩ := read z₁ zb
    have zf₀ := (r.eval_trace_l I aD (show Sp_inter_d D z z₀ from trc)).mpr hf
    have zf₁ := (r.eval_trace_l I aB (show Sp_inter_d B z z₁ from trb)).mpr lf
    have same := r.eval_unique_l I Z.1 zf₀ zf₁
    subst l
    obtain ⟨s,_,hh⟩ := hf
    have hz := (bs h).mp (fg.output_mem_of_pairMember hh)
    exact (hz.1.2 i j u hij liu).symm ▸ iv
  have exactValue : v = x := by
    apply ZE.1.eq_of_same_members
    intro p
    constructor
    · intro pv
      obtain ⟨d,t,c,_,ct,⟨z,zpair,zτ⟩,gc,rfl⟩ := (vals p).mp pv
      obtain ⟨i,iw,j,jw,d',t',c',pair,ct',_,zpair',dec⟩ := (code z).mp zτ
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M zpair zpair'
      have eD : e.map d = e.map d' := qval_unique_l (ck _ _ ct) (ck _ _ ct')
      obtain rfl := e.inj eD
      obtain ⟨z',zp,zx⟩ := decide i j c gc dec iw
      exact (kpair_unique_l E ZE.1 (image_kpair_l e.map e.full pair) zp) ▸ zx
    · intro px
      obtain ⟨i,iw,j,jw,pair⟩ := fx.1 p px
      obtain ⟨n,nw,rfl⟩ := (e.full _ _).mp iw
      obtain ⟨m,mw,rfl⟩ := (e.full _ _).mp jw
      obtain ⟨c,gc,le,read⟩ := rows n m ⟨p,pair,px⟩
      obtain ⟨d,dp'⟩ := I.total n m
      obtain ⟨t,ct,_,_⟩ := zf_check_l M Z ap d
      obtain ⟨z,zt⟩ := I.total t c
      exact (vals p).mpr ⟨d,t,c,(dp d).mpr ⟨n,nw,m,mw,dp'⟩,ct,
        ⟨z,zt,(code _).mpr ⟨n,nw,m,mw,d,t,c,dp',ct,(g.proper _ gc).1,zt,le,read⟩⟩,gc,
        kpair_unique_l E ZE.1 (image_kpair_l e.map e.full dp') pair⟩
  exact ⟨τ,(pool _).mpr ⟨r.condition,r.support,r.graph,ap,dV,fV,code⟩,name,exactValue ▸ val⟩
end Coverage

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
theorem steel_ct_real_name_cover {w δ V P U : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (car : Ct_carrier_d I w V P)
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b) :
    ∃ A, M.CardinalLessOrEqual I A δ ∧ (∀ τ, M.mem τ A → Name_d M P τ) ∧
      ∀ {G}, Generic_d M P U P G →
        ∀ (e : FullMap M (extension_l M Z P U P G)),
          (∀ a, Gval_d M P U P G a (e.map a)) →
          ∀ x, Fn0_d (e.map w) (e.map w) x → ∃ τ, M.mem τ A ∧ Qval_d M P U P G τ x := by
  obtain ⟨D,A,dp,asz,pool⟩ := steel_code_name_pool C hw wd rank car
  refine ⟨A,asz,?_,fun {G} g e ground x fx => ?_⟩
  · intro τ ta
    obtain ⟨a,d,f,ap,_,_,code⟩ := (pool _).mp ta
    obtain ⟨υ,read,bnd⟩ := steel_code_name_exists Z ap (d:=d) (f:=f) dp
    exact steel_code_name_unique Z read code ▸ bnd.name_l Z ap
  · obtain ⟨τ,ta,_,v⟩ := steel_tower_code_name_value C ord g hw rank car wd dp pool e ground fx
    exact ⟨τ,ta,v⟩

#print axioms steel_code_name_pool
#print axioms steel_tower_code_name_value
#print axioms steel_ct_real_name_cover
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
