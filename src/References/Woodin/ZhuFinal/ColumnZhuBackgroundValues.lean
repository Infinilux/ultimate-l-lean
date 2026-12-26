import ColumnZhuLowBackground

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3800000

/-- The actual native background quotient has a TRUE set valuation graph
for ALL its old names, not merely selected external evaluations. Retaining
the old quotient graph makes Qval and ambient accepted-edge recursion
agree by the literal member equation, without external Acc. -/
theorem zhu_background_value_table
    {c D T : M.Domain} (source : Smem_d I c D T) (tr : M.TransitiveSet D)
    (native : (smdl_structure_l I (R:=T) source.1.2.1).Models ZF)
    {Q R z : (smdl_structure_l I (R:=T) source.1.2.1).Domain} {K : M.Domain}
    (O : Cond_order_d (smdl_structure_l I (R:=T) source.1.2.1) Q R z)
    (gset : Gset_d Q.val R.val z.val D K) :
    let N := smdl_structure_l I (R:=T) source.1.2.1
    let G : N.Domain→Prop := fun p=>M.mem p.val K
    let E := extension_l N native Q R z G
    ∃ A P Y F,
      M.MemberSubset A D ∧ (∀ t : N.Domain,M.mem t.val A↔Name_d N Q t)∧
      Nv_edges_d K A P ∧ Wc_map_d A P Y F∧
      ∃ e : E.Domain→M.Domain,Function.Injective e∧
        (∀ x,M.mem (e x) Y)∧(∀ y,M.mem y Y→∃ x,e x=y)∧
        (∀ x y,M.mem y (e x)↔∃ v,E.mem v x∧e v=y)∧
        ∀ t x,Qval_d N Q R z G t x→Rd_entry_d t.val (e x) F := by
  let N := smdl_structure_l I (R:=T) source.1.2.1
  let G : N.Domain→Prop := fun p=>M.mem p.val K
  let E := extension_l N native Q R z G
  have gn := ((source.generic_code_l I Z.1 tr (ZF.modelsKP native) Q R z K).mp gset).2
  obtain ⟨A,q,C,S,code⟩ := bg_quotient_l Z source tr native O gset
  obtain ⟨Y,J,Ytr,graph,bij,e,ei,range,full,keep⟩ := bg_quot_collapse_l Z source tr native O gset code
  obtain ⟨F,FN,fr⟩ := ZF.exists_compositionFunction Z I (fn0_function_l (ZF.modelsKP Z) code.function) bij.1.1
  have fn := fn0_of_function_l (ZF.modelsKP Z) FN
  have values (t : N.Domain) (x : E.Domain) (tx : Qval_d N Q R z G t x) :
      Rd_entry_d t.val (e x) F := by
    have tA := (code.names t).mpr (qval_name_l tx)
    obtain ⟨a,_,ta⟩ := code.function.2.1 t.val tA
    exact (fr t.val (e x)).mpr ⟨tA,a,ta,keep t x a tx ta⟩
  have onto y (hy : M.mem y Y) : ∃ x,e x=y := by
    obtain ⟨a,aC,ay⟩ := bij.2 y hy
    obtain ⟨t,ta⟩ := code.onto a aC
    let tN : N.Domain := ⟨t,code.inside t (code.function.bound_l ta).1⟩
    obtain ⟨x,tx⟩ := name_value_l (R:=R) (z:=z) (U:=G) ((code.names tN).mp (code.function.bound_l ta).1)
    exact ⟨x,bij.1.1.1.2 a (e x) y (keep tN x a tx ta) ay⟩
  obtain ⟨P,Y',F',edges,ev⟩ := nv_eval_exists_l Z K A
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have ih := smem_full_l I source tr
  have entr := image_entry_iff_l i ii ih (KP.exists_pair (ZF.modelsKP native)) Z.1
  have wmap : Wc_map_d A P Y F := by
    refine ⟨Ytr,fn,?_,?_⟩
    · intro y yY
      obtain ⟨x,rfl⟩ := onto y yY
      obtain ⟨t,nt,tx⟩ := value_name_l x
      exact ⟨t.val,(code.names t).mpr nt,values t x tx⟩
    · intro t tA v vY tv y yY
      let tN : N.Domain := ⟨t,code.inside _ tA⟩
      obtain ⟨x,tx⟩ := name_value_l (R:=R) (z:=z) (U:=G) ((code.names tN).mp tA)
      have eq := fn.2.2 t tA v vY (e x) (range x) tv (values tN x tx)
      subst v
      constructor
      · intro hy
        obtain ⟨x',xx',rfl⟩ := (full x y).mp hy
        obtain ⟨s,b,sb,bG,sx⟩ := (qval_mem_l O native gn tx).mp xx'
        have sA := (code.names s).mpr (qval_name_l sx)
        have st := (edges.read s.val t).mpr ⟨sA,tA,b.val,bG,(entr s b tN).mp sb⟩
        exact ⟨s.val,sA,st,values s x' sx⟩
      · rintro ⟨s,sA,st,sy⟩
        let sN : N.Domain := ⟨s,code.inside _ sA⟩
        obtain ⟨b,bK,sb⟩ := ((edges.read s t).mp st).2.2
        obtain ⟨p,pt,pp⟩ := sb
        have pD := tr t tN.property p pp
        have bD := (trans_kpair_l tr pD pt).2
        let bN : N.Domain := ⟨b,bD⟩
        obtain ⟨x',sx⟩ := name_value_l (R:=R) (z:=z) (U:=G) ((code.names sN).mp sA)
        have eqy := fn.2.2 s sA y yY (e x') (range x') sy (values sN x' sx)
        exact (full x y).mpr ⟨x',(qval_mem_l O native gn tx).mpr ⟨sN,bN,(entr sN bN tN).mpr ⟨p,pt,pp⟩,bK,sx⟩,eqy.symm⟩
  exact ⟨A,P,Y,F,code.inside,code.names,edges,wmap,e,ei,range,onto,full,values⟩

#print axioms zhu_background_value_table
end UltimateL.RouteCol
