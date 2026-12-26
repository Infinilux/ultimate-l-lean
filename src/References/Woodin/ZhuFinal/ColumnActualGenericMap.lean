import ColumnSupportValuation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def ActualQValue (P T b : N.Domain) (H : M.Domain)
    (x : (extension_l N W P T b (fun p=>M.mem (e.map p) H)).Domain) (u : M.Domain) : Prop :=
  ∃ t S R V F,Qval_d N P T b (fun p=>M.mem (e.map p) H) t x ∧
    N.mem t S ∧ Supp_d N P S ∧ Nv_edges_d H (e.map S) R ∧
    Wc_map_d (e.map S) R V F ∧ Rd_entry_d (e.map t) u F

include Z in
theorem actual_qvalue_exists {P T b : N.Domain} {H : M.Domain}
    (x : (extension_l N W P T b (fun p=>M.mem (e.map p) H)).Domain) :
    ∃ u, ActualQValue W e P T b H x u := by
  obtain ⟨t,⟨S,ts,supp⟩,tx⟩ := value_name_l x
  obtain ⟨R,V,F,edges,ev⟩ := nv_eval_exists_l Z H (e.map S)
  obtain ⟨u,_,tu⟩ := ev.function.2.1 (e.map t) (e.mem.mpr ts)
  exact ⟨u,t,S,R,V,F,tx,ts,supp,edges,ev,tu⟩

include Z in
theorem actual_qvalue_eq_iff {P T b : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H))
    {x y : (extension_l N W P T b (fun p=>M.mem (e.map p) H)).Domain} {u v : M.Domain}
    (xu : ActualQValue W e P T b H x u) (yv : ActualQValue W e P T b H y v) :
    u=v ↔ x=y := by
  obtain ⟨t,S,R,V,F,tx,ts,ss,er,vf,tu⟩ := xu
  obtain ⟨q,A,B,L,G,qy,qa,sa,eb,vg,qv⟩ := yv
  obtainₛ C,cr := ⟪S ∪ A⟫ using I
  have sc : Supp_d N P C := by
    intro a ac p ap
    rcases (cr a).mp ac with as|aa
    · obtain ⟨s,b,sp,st,bp⟩ := ss a as p ap
      exact ⟨s,b,sp,(cr s).mpr (.inl st),bp⟩
    · obtain ⟨s,b,sp,st,bp⟩ := sa a aa p ap
      exact ⟨s,b,sp,(cr s).mpr (.inr st),bp⟩
  have ts' := (cr t).mpr (.inl ts)
  have qa' := (cr q).mpr (.inr qa)
  obtain ⟨E,K',Kf,ee,ev⟩ := nv_eval_exists_l Z H (e.map C)
  obtain ⟨u',_,tu'⟩ := ev.function.2.1 (e.map t) (e.mem.mpr ts')
  obtain ⟨v',_,qv'⟩ := ev.function.2.1 (e.map q) (e.mem.mpr qa')
  have push (D : N.Domain) : Supp_d N P D ↔ Supp_d M (e.map P) (e.map D) := image_supp_l (ZF.modelsKP W) Z.1 e.map e.inj e.full
  obtain rfl : u=u' := actual_support_values_cohere Z hH ((push S).mp ss) ((push C).mp sc) er ee vf ev _ _ _ tu tu'
  obtain rfl : v=v' := actual_support_values_cohere Z hH ((push A).mp sa) ((push C).mp sc) eb ee vg ev _ _ _ qv qv'
  exact actual_support_value_quot_eq Z W e O hH gen sc ee ev t q x y u v ts' qa' tx qy tu' qv'

include Z in
theorem actual_qvalue_mem_iff {P T b : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H))
    {x : (extension_l N W P T b (fun p=>M.mem (e.map p) H)).Domain} {u : M.Domain}
    (xu : ActualQValue W e P T b H x u) :
    ∀ v,M.mem v u ↔ ∃ y,(extension_l N W P T b (fun p=>M.mem (e.map p) H)).mem y x ∧ ActualQValue W e P T b H y v := by
  let G : N.Domain → Prop := fun p=>M.mem (e.map p) H
  let L := extension_l N W P T b G
  obtain ⟨t,S,R,V,F,tx,ts,ss,edges,ev,tu⟩ := xu
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  intro v
  constructor
  · intro vu
    have vv := ev.transitive u (ev.function.bound_l tu).2 v vu
    obtain ⟨a,as,ar,av⟩ := (ev.equation (e.map t) (e.mem.mpr ts) u (ev.function.bound_l tu).2 tu v vv).mp vu
    obtain ⟨a',as',rfl⟩ := (e.full S a).mp as
    obtain ⟨_,_,p,ph,at'⟩ := (edges.read _ _).mp ar
    obtain ⟨p',pp,rfl⟩ := (e.full P p).mp (hH p ph)
    obtain ⟨y,ay⟩ := name_value_l (R:=T) (z:=b) (U:=G) (show Name_d N P a' from ⟨S,as',ss⟩)
    exact ⟨y,(qval_mem_l O W gen tx).mpr ⟨a',p',(ent ..).mpr at',ph,ay⟩,a',S,R,V,F,ay,as',ss,edges,ev,av⟩
  · rintro ⟨y,yx,yv⟩
    obtain ⟨a,p,at',pg,ay⟩ := (qval_mem_l O W gen tx).mp yx
    have as := (supp_entry_l N ss ts at').1
    have ar := (edges.read _ _).mpr ⟨e.mem.mpr as,e.mem.mpr ts,e.map p,pg,(ent ..).mp at'⟩
    obtain ⟨v',vv,av⟩ := ev.function.2.1 (e.map a) (e.mem.mpr as)
    obtain rfl : v=v' := (actual_qvalue_eq_iff W Z e O hH gen yv
      ⟨a,S,R,V,F,ay,as,ss,edges,ev,av⟩).mpr rfl
    exact (ev.equation (e.map t) (e.mem.mpr ts) u (ev.function.bound_l tu).2 tu v vv).mpr
      ⟨e.map a,e.mem.mpr as,ar,av⟩

include Z in
/-- A full-member realization of an arbitrary genuine inner generic
extension in a common actual ZF model containing its filter.
No external well-foundedness of either model is assumed. -/
theorem actual_generic_full_map {P T b : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H)) :
    ∃ j : FullMap (extension_l N W P T b (fun p=>M.mem (e.map p) H)) M,
      ∀ x, ActualQValue W e P T b H x (j.map x) := by
  let j := fun x => (actual_qvalue_exists W Z e (P:=P) (T:=T) (b:=b) (H:=H) x).choose
  have law x : ActualQValue W e P T b H x (j x) := (actual_qvalue_exists W Z e x).choose_spec
  refine ⟨⟨j,(fun x y h=>(actual_qvalue_eq_iff W Z e O hH gen (law x) (law y)).mp h),?_⟩,law⟩
  intro x v
  refine (actual_qvalue_mem_iff W Z e O hH gen (law x) v).trans ⟨?_,?_⟩
  · rintro ⟨y,yx,yv⟩
    exact ⟨y,yx,(actual_qvalue_eq_iff W Z e O hH gen (law y) yv).mpr rfl⟩
  · rintro ⟨y,yx,rfl⟩
    exact ⟨y,yx,law y⟩
#print axioms actual_generic_full_map
end UltimateL.RouteCol
