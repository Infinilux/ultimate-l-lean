import ColumnZhuEvalUnion

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

noncomputable def zhuTupleQuery {n : Nat} (φ : UnarySchema (n+1)) : BinarySchema 0 := {
  code := closedₛ[by
    exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,rt_record_closed_l _ _ φ.code.closed rfl⟩]
    .existsE (.conj (kpair0_m .newest (.bound 1) (.bound 2)) (rt_record_m φ.code.erase .newest)) }

theorem zhu_tuple_query_read (ext : Extensional M)
    (pair : ∀ x y : M.Domain,∃ p,KPair_d M p x y)
    {n : Nat} (φ : UnarySchema (n+1)) (v : Fin (n+1)→M.Domain) (p y f : M.Domain)
    (tu : Rt_tuple_d v p) :
    (zhuTupleQuery φ).denote ⟨Fin.elim0,fun _=>f⟩ p y ↔ φ.denote ⟨v,fun _=>f⟩ y := by
  simp only [zhuTupleQuery,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l ext,rt_record_sat_l ext _ _ _ φ.code.closed]
  change (∃ q,KPair_d M q y p∧∃ v',Rt_tuple_d v' q∧Formula.satisfies (⟨v',fun _=>f⟩ : Env M (n+2)) φ.code.erase) ↔
    Formula.satisfies ((⟨v,fun _=>f⟩ : Env M (n+1)).push y) φ.code.erase
  constructor
  · rintro ⟨q,qp,v',tv,hr⟩
    have tup : Rt_tuple_d (Fin.cases y v) q := ⟨p,qp,tu⟩
    have eq := rt_tuple_inj_l tv tup
    exact (Formula.closed_env_l _ φ.code.closed (by
      change v' = ((⟨v,fun _=>f⟩ : Env M (n+1)).push y).bound
      rw [eq]; funext i; refine Fin.cases ?_ (fun j=>?_) i <;> rfl)).mp hr
  · intro hr
    obtain ⟨q,qp⟩ := pair y p
    let e : Fin (n+2)→M.Domain := Fin.cases y v
    have te : Rt_tuple_d e q := ⟨p,qp,tu⟩
    refine ⟨q,qp,e,te,?_⟩
    exact (Formula.closed_env_l _ φ.code.closed (by
      funext i; refine Fin.cases ?_ (fun j=>?_) i <;> rfl)).mpr hr

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
theorem zhu_eval_tuple {X G : M.Domain}
    (pairClosed : ∀ x y p,ZhuEvalValue X G x→ZhuEvalValue X G y→KPair_d M p x y→ZhuEvalValue X G p)
    {n : Nat} (v : Fin (n+1)→M.Domain) (inside : ∀ i,ZhuEvalValue X G (v i)) :
    ∃ p,ZhuEvalValue X G p∧Rt_tuple_d v p := by
  induction n with
  | zero => exact ⟨v 0,inside 0,rfl⟩
  | succ n ih =>
    obtain ⟨q,qG,qv⟩ := ih (fun i=>v i.succ) (fun i=>inside i.succ)
    obtain ⟨p,pp⟩ := I.total (v 0) q
    exact ⟨p,pairClosed _ _ _ (inside 0) qG pp,q,pp,qv⟩

/-- True finite existential queries with arbitrary nonempty parameter lists.
The finite parameters are packed by literal evaluated representatives;
no full satisfaction predicate on a nonstandard model is inferred. -/
theorem zhu_eval_finite_witness
    {w χ H c R X d T G : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (gsub : M.MemberSubset G X)
    (dir : ∀ a b,M.mem a G→M.mem b G→∃ e,M.mem e G∧
      (∃ t,M.mem t e∧Ch_hit_d e X t)∧Ft_le_d e a∧Ft_le_d e b)
    (hn : Nonempty {x // M.mem x H})
    {n : Nat} (φ : UnarySchema (n+1)) (ρ : Env (rt_model_l H hn) (n+1))
    (inside : ∀ i,ZhuEvalValue X G (ρ.bound i).val)
    (ex : ∃ y,φ.denote ρ y) :
    ∃ y : (rt_model_l H hn).Domain,ZhuEvalValue X G y.val∧φ.denote ρ y := by
  let N := rt_model_l H hn
  let tr := ZF.h_transitive_l I Z hH
  let v : Fin (n+1)→N.Domain := ρ.bound
  let f := ρ.bound 0
  obtain ⟨p,pG,tu⟩ := zhu_eval_tuple CM
    (fun _ _ _ hx hy pp=>zhu_eval_pair CM hw reg above hH model sub elem gsub dir hx hy pp)
    (fun i=>(v i).val) inside
  obtain ⟨a,aG,F,FX,B,BX,fn,t,ta,ht,tp⟩ := pG
  let pN : N.Domain := ⟨p,tr B (sub.subset _ BX) p (fn.bound_l tp).2⟩
  have pG' : ZhuEvalValue X G p := ⟨a,aG,F,FX,B,BX,fn,t,ta,ht,tp⟩
  have tn : Rt_tuple_d v pN := (rt_tuple_source_l Z.1 tr hn v pN).mpr tu
  have pair (x y : N.Domain) : ∃ p,KPair_d N p x y := by
    obtain ⟨q,qp⟩ := I.total x.val y.val
    have qH := ZFC.h_kpair_l CM hw reg above hH qp x.property y.property
    let qN : N.Domain := ⟨q,qH⟩
    let σ : Env N 3 := ⟨fun i=>[qN,x,y].get i,fun _=>x⟩
    exact ⟨qN,(kpair0_sat_l (rt_model_ext_l Z.1 tr hn) σ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      ((rt_model_delta_l tr hn (kpair0_delta_l ..) σ).mpr
        ((kpair0_sat_l Z.1 (image_env_l (fun (x : N.Domain)=>x.val) σ) (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr qp))⟩
  have rd y : (zhuTupleQuery φ).denote ⟨Fin.elim0,fun _=>f⟩ pN y ↔ φ.denote ρ y := by
    apply (zhu_tuple_query_read (rt_model_ext_l Z.1 tr hn) pair φ v pN y f tn).trans
    simp only [schema_eval]
    exact Formula.closed_env_l _ φ.code.closed rfl
  obtain ⟨y,yG,hy⟩ := zhu_eval_binary_witness CM hw reg above hH model sub elem gsub hn (zhuTupleQuery φ) pN f pG'
    (by obtain ⟨y,hy⟩:=ex;exact ⟨y,(rd y).mpr hy⟩)
  exact ⟨y,yG,(rd y).mp hy⟩

#print axioms zhu_tuple_query_read
#print axioms zhu_eval_tuple
#print axioms zhu_eval_finite_witness
end UltimateL.RouteCol
