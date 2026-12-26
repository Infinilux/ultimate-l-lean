import ColumnBisimUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate AcceptedEq / acceptedEq_m (D H a c) in M :=
  ⟪∃ u A,kpair0_sat_l(u,a,c) ∧ rd_entry0_sat_l(u,A,D) ∧ ∃ p ∈ H,p ∈ A⟫

include W Z in
theorem actual_name_eq_bisim {P T b S : N.Domain} {H R : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H)) (supp : Supp_d N P S)
    (edges : Nv_edges_d H (e.map S) R) :
    ∃ E, ExactBisimGraph (e.map S) R E ∧
      ∀ a c (_as : N.mem a S) (_cs : N.mem c S) x y,
        Qval_d N P T b (fun p=>M.mem (e.map p) H) a x →
        Qval_d N P T b (fun p=>M.mem (e.map p) H) c y →
        (Rd_entry_d (e.map a) (e.map c) E ↔ x=y) := by
  let G : N.Domain → Prop := fun p=>M.mem (e.map p) H
  let L := extension_l N W P T b G
  obtain ⟨X,D,B,prod,df,tab⟩ := ground_eq_table W (P:=P) (T:=T) (b:=b) (S:=S)
  have df' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full df
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  let S' := e.map S
  let D' := e.map D
  obtainₛ E,_ep,er := ⟪a,c ∈ S' | AcceptedEq(D',H,a,c)⟫ using J
  have qlaw a c (as : N.mem a S) (cs : N.mem c S) {x y : L.Domain}
      (ax : Qval_d N P T b G a x) (cy : Qval_d N P T b G c y) :
      Rd_entry_d (e.map a) (e.map c) E ↔ x=y := by
    refine ((er _ _).trans (and_iff_right (e.mem.mpr as))).trans ((and_iff_right (e.mem.mpr cs)).trans
      (?_ : AcceptedEq D' H (e.map a) (e.map c) ↔ ∃ p,G p ∧ Eq_force_d N P T b p a c) |>.trans
      (qval_eq_l O W gen ax cy))
    constructor
    · rintro ⟨u,A,uc,ua,p,pH,pA⟩
      obtain ⟨v,vc⟩ := I.total a c
      obtain rfl : u=e.map v := kpair_unique_l M Z.1 uc (image_kpair_l e.map e.full vc)
      have vx := (prod v).mpr ⟨a,as,c,cs,vc⟩
      obtain ⟨B',bb,vb⟩ := df.2.2 v vx
      obtain rfl : A=e.map B' := df'.1.2 (e.map v) A (e.map B') ua ((entry ..).mp vb)
      obtain ⟨q,qp,rfl⟩ := (e.full P p).mp (hH p pH)
      exact ⟨q,pH,((tab a c q as cs).mpr ⟨v,B',vc,vb,e.mem.mp pA⟩).1⟩
    · rintro ⟨p,pg,force⟩
      obtain ⟨v,B',vc,vb,pb⟩ := (tab a c p as cs).mp ⟨force,(gen.proper p pg).1⟩
      exact ⟨e.map v,e.map B',image_kpair_l e.map e.full vc,(entry ..).mp vb,e.map p,pg,e.mem.mpr pb⟩
  have child a c : Rd_entry_d (e.map a) (e.map c) R ↔
      N.mem a S ∧ N.mem c S ∧ ∃ p,G p ∧ Entry_d N a p c := by
    constructor
    · intro ac
      obtain ⟨as,cs,p,ph,ap⟩ := (edges.read _ _).mp ac
      obtain ⟨q,qp,rfl⟩ := (e.full P p).mp (hH p ph)
      exact ⟨e.mem.mp as,e.mem.mp cs,q,ph,(entry ..).mpr ap⟩
    · rintro ⟨as,cs,p,pg,ap⟩
      exact (edges.read _ _).mpr ⟨e.mem.mpr as,e.mem.mpr cs,e.map p,pg,(entry ..).mp ap⟩
  have qm {c : N.Domain} (cs : N.mem c S) {y v : L.Domain} (cy : Qval_d N P T b G c y) :
      L.mem v y ↔ ∃ a,N.mem a S ∧ Rd_entry_d (e.map a) (e.map c) R ∧ Qval_d N P T b G a v := by
    constructor
    · intro vy
      obtain ⟨a,p,ap,pg,av⟩ := (qval_mem_l O W gen cy).mp vy
      have as := (supp_entry_l N supp cs ap).1
      exact ⟨a,as,(child a c).mpr ⟨as,cs,p,pg,ap⟩,av⟩
    · rintro ⟨a,as,ac,av⟩
      obtain ⟨_,_,p,pg,ap⟩ := (child a c).mp ac
      exact (qval_mem_l O W gen cy).mpr ⟨a,p,ap,pg,av⟩
  refine ⟨E,?_,fun a c as cs x y ax cy=>qlaw a c as cs ax cy⟩
  intro a c as cs
  obtain ⟨a',as',rfl⟩ := (e.full S a).mp as
  obtain ⟨c',cs',rfl⟩ := (e.full S c).mp cs
  obtain ⟨x,ax⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P a' from ⟨S,as',supp⟩)
  obtain ⟨y,cy⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P c' from ⟨S,cs',supp⟩)
  refine (qlaw a' c' as' cs' ax cy).trans ⟨?_,?_⟩
  · intro same
    refine ⟨?_,?_⟩
    · intro u us ur
      obtain ⟨u',us',rfl⟩ := (e.full S u).mp us
      obtain ⟨v,uv⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P u' from ⟨S,us',supp⟩)
      have vx := (qm as' ax).mpr ⟨u',us',ur,uv⟩
      obtain ⟨d,ds,dr,dv⟩ := (qm cs' cy).mp (same ▸ vx)
      exact ⟨e.map d,e.mem.mpr ds,dr,(qlaw u' d us' ds uv dv).mpr rfl⟩
    · intro v vs vr
      obtain ⟨v',vs',rfl⟩ := (e.full S v).mp vs
      obtain ⟨u,vu⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P v' from ⟨S,vs',supp⟩)
      have uy := (qm cs' cy).mpr ⟨v',vs',vr,vu⟩
      obtain ⟨d,ds,dr,du⟩ := (qm as' ax).mp (same.symm ▸ uy)
      exact ⟨e.map d,e.mem.mpr ds,dr,(qlaw d v' ds vs' du vu).mpr rfl⟩
  · intro match'
    apply (extension_ext_l O W gen).eq_of_same_members
    intro v
    constructor
    · intro vx
      obtain ⟨u,us,ur,uv⟩ := (qm as' ax).mp vx
      obtain ⟨d,ds,dr,ud⟩ := match'.1 (e.map u) (e.mem.mpr us) ur
      obtain ⟨d',ds',rfl⟩ := (e.full S d).mp ds
      obtain ⟨q,dq⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P d' from ⟨S,ds',supp⟩)
      have same := (qlaw u d' us ds' uv dq).mp ud
      exact (qm cs' cy).mpr ⟨d',ds',dr,same.symm ▸ dq⟩
    · intro vy
      obtain ⟨d,ds,dr,dv⟩ := (qm cs' cy).mp vy
      obtain ⟨u,us,ur,ud⟩ := match'.2 (e.map d) (e.mem.mpr ds) dr
      obtain ⟨u',us',rfl⟩ := (e.full S u).mp us
      obtain ⟨q,uq⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P u' from ⟨S,us',supp⟩)
      have same := (qlaw u' d us' ds uq dv).mp ud
      exact (qm as' ax).mpr ⟨u',us',ur,same ▸ uq⟩
#print axioms actual_name_eq_bisim
end UltimateL.RouteCol
