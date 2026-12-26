import ColumnZhuQuerySound
import YesMetaZFC.SetTheory.Stationary.CountableSharpBadShell
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}

section
variable (Z : M.Models ZF)
set_predicate_rule zhu_nr_base := nr_base_sat_l
set_predicate_rule zhu_nr_edge := nr_edge_sat_l

/-- Literal fixed-name evaluation: the actual accepted function-name
condition and every named graph edge remain in one generic. -/
set_predicate ZhuNamedQuery / zhu_named_query_m (B Q T w b τ G x) in M using Z.1 :=
  ⟪∃ d ∈ B, d ∈ G ∧ zhu_nr_base(B,Q,T,w,b,τ,d) ∧
    ∀ i y, entry_sat_l(i,y,x) ↔ i ∈ B ∧ y ∈ B ∧ ∃ p ∈ B, p ∈ G ∧
      zhu_nr_edge(B,Q,T,b,τ,i,y,p)⟫
end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

include Z in
theorem zhu_named_query_exact {c B L G x:M.Domain}
    (src:Smem_d I c B L) (tr:M.TransitiveSet B)
    (native:(smdl_structure_l I (R:=L) src.1.2.1).Models ZF)
    (Q T w b τ:(smdl_structure_l I (R:=L) src.1.2.1).Domain)
    (O:Cond_order_d _ Q T Q)
    (gen:Generic_d _ Q T Q (fun p=>M.mem p.val G)) (bg:M.mem b.val G) :
    ZhuNamedQuery B Q.val T.val w.val b.val τ.val G x ↔
      Fn_value_d native Subtype.val Q T Q w τ (fun p=>M.mem p.val G) x := by
  let N:=smdl_structure_l I (R:=L) src.1.2.1
  let W:=extension_l N native Q T Q (fun p=>M.mem p.val G)
  constructor
  · rintro ⟨d,dB,dg,base,read⟩
    let d₀:N.Domain:=⟨d,dB⟩
    obtain_dep ⟨t,check,typed⟩ := (nr_base_read_l I src tr native.1 Q T w b τ d₀).mp base
    obtain_dep ⟨j,checks,_,_⟩:=check_map_l O native gen bg
    obtain_dep ⟨y,value⟩:=name_value_l (R:=T) (z:=Q) (U:=fun p:N.Domain=>M.mem p.val G) typed.2.2.1
    let ground := fun a => (gval_check_map_l O native gen bg j checks a (j a)).mpr rfl
    have fn:=fn_name_val_l O native gen typed dg (checks w t check) (checks w t check) value
    refine ⟨j,y,value,ground,fn0_of_function_l (ZF.modelsKP (preserves_zf_l O native gen)) fn,?_⟩
    intro i a
    refine (read i a).trans ?_
    constructor
    · rintro ⟨iB,aB,p,pB,pg,edge⟩
      let i₀:N.Domain:=⟨i,iB⟩
      let a₀:N.Domain:=⟨a,aB⟩
      let p₀:N.Domain:=⟨p,pB⟩
      exact ⟨i₀,a₀,rfl,rfl,(nentry_truth_l native O gen bg value j checks i₀ a₀).mp
        ⟨p₀,pg,(nr_edge_read_l I src tr native.1 Q T b τ i₀ a₀ p₀).mp edge⟩⟩
    · rintro ⟨i₀,a₀,rfl,rfl,edge⟩
      obtain_dep ⟨p,pg,np⟩ := (nentry_truth_l native O gen bg value j checks i₀ a₀).mpr edge
      exact ⟨i₀.property,a₀.property,p.val,p.property,pg,(nr_edge_read_l I src tr native.1 Q T b τ i₀ a₀ p).mpr np⟩
  · rintro ⟨j,y,value,ground,fn,read⟩
    obtain_dep ⟨d,t,t',dg,ct,ct',typed⟩:=fn_name_of_value_l native O gen bg j ground value fn
    have eq:=check_unique_l N native.1 (check_ind_l N native) b w t t' ct ct'
    subst t'
    obtain_dep ⟨j',checks,_,_⟩:=check_map_l O native gen bg
    have same:j'=j:=funext fun a=>(gval_check_map_l O native gen bg j' checks a (j a)).mp (ground a)
    subst j'
    refine ⟨d.val,d.property,dg,(nr_base_read_l I src tr native.1 Q T w b τ d).mpr ⟨t,ct,typed⟩,?_⟩
    intro i a
    refine (read i a).trans ?_
    constructor
    · rintro ⟨i₀,a₀,rfl,rfl,edge⟩
      obtain_dep ⟨p,pg,np⟩ := (nentry_truth_l native O gen bg value j checks i₀ a₀).mpr edge
      exact ⟨i₀.property,a₀.property,p.val,p.property,pg,(nr_edge_read_l I src tr native.1 Q T b τ i₀ a₀ p).mpr np⟩
    · rintro ⟨iB,aB,p,pB,pg,edge⟩
      let i₀:N.Domain:=⟨i,iB⟩
      let a₀:N.Domain:=⟨a,aB⟩
      let p₀:N.Domain:=⟨p,pB⟩
      exact ⟨i₀,a₀,rfl,rfl,(nentry_truth_l native O gen bg value j checks i₀ a₀).mp
        ⟨p₀,pg,(nr_edge_read_l I src tr native.1 Q T b τ i₀ a₀ p₀).mp edge⟩⟩

#print axioms zhu_named_query_exact
end YesMetaZFC.SetTheory.Stationary
