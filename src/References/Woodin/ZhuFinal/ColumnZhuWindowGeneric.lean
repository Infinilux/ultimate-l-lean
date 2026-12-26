import ColumnZhuCheckedWindow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

include Z in
/-- A literal generic on an actual transitive window is generic over
the whole ground whenever that window contains every subset of the
small condition set. No elementary assumption about the whole window
is needed for genericity. -/
theorem zhu_window_generic_global {X c L : M.Domain}
    (src:Smem_d I c X L) (tr:M.TransitiveSet X)
    (native:(smdl_structure_l I (R:=L) src.1.2.1).Models ZF)
    (q t:(smdl_structure_l I (R:=L) src.1.2.1).Domain)
    (cover:∀ D,M.MemberSubset D q.val→M.mem D X)
    {G:(smdl_structure_l I (R:=L) src.1.2.1).Domain→Prop}
    (gen:Generic_d _ q t q G) :
    ∃ H:M.Domain→Prop,Generic_d M q.val t.val q.val H∧∀ p,H p↔∃ p₀,G p₀∧p₀.val=p := by
  let A:=smdl_structure_l I (R:=L) src.1.2.1
  let H:M.Domain→Prop:=fun p=>∃ p₀:A.Domain,G p₀∧p₀.val=p
  have ii:Function.Injective (Subtype.val:A.Domain→M.Domain):=fun _ _ e=>Subtype.ext e
  have full:=smem_full_l I src tr
  have entry (p r:A.Domain):Entry_d A p r t↔Entry_d M p.val r.val t.val:=
    (image_entry_iff_l Subtype.val ii full (KP.exists_pair (ZF.modelsKP native)) Z.1 p r t)
  have mem (p:A.Domain):A.mem p q↔M.mem p.val q.val := smem_member_l I src.1 src.2 p q
  refine ⟨H,⟨?_,?_,?_,?_,?_⟩,fun _=>Iff.rfl⟩
  · rintro p ⟨p₀,hp,rfl⟩
    exact ⟨(mem p₀).mp (gen.proper p₀ hp).1,fun eq=>(gen.proper p₀ hp).2 (Subtype.ext eq)⟩
  · obtain ⟨p,hp⟩:=gen.inhabited
    exact ⟨p.val,p,hp,rfl⟩
  · rintro p r ⟨p₀,hp,rfl⟩ hr pr
    let r₀:A.Domain:=⟨r,tr q.val q.property r hr⟩
    exact ⟨r₀,gen.upward p₀ r₀ hp ((mem r₀).mpr hr) ((entry p₀ r₀).mpr pr),rfl⟩
  · rintro p r ⟨p₀,hp,rfl⟩ ⟨r₀,hr,rfl⟩
    obtain ⟨s,hs,sp,sr⟩:=gen.directed p₀ r₀ hp hr
    exact ⟨s.val,⟨s,hs,rfl⟩,(entry s p₀).mp sp,(entry s r₀).mp sr⟩
  · rintro p ⟨p₀,hp,rfl⟩ D dense
    obtain_dep ⟨D',cap⟩:=KP.intersection_exists_d (ZF.modelsKP Z) D q.val
    have sub:M.MemberSubset D' q.val:=fun x hx=>((cap x).mp hx).2
    let d:A.Domain:=⟨D',cover D' sub⟩
    have dense':Dense_d M q.val t.val q.val (fun r=>M.mem r D') p₀.val:=by
      intro r hr
      obtain ⟨s,hs,sd⟩:=dense r hr
      exact ⟨s,hs,(cap s).mpr ⟨sd,hs.1⟩⟩
    have small:Dense_d A q t q (fun r=>A.mem r d) p₀ :=
      (image_dense_set_kp_l Z.1 Subtype.val ii full (ZF.modelsKP native)).mp dense'
    obtain ⟨s,hs,sd⟩:=gen.meets p₀ hp d small
    exact ⟨s.val,⟨s,hs,rfl⟩,((cap s.val).mp ((image_member_l Subtype.val ii full).mpr sd)).1⟩

include Z in
theorem zhu_window_rank_subsets {χ V X Q:M.Domain}
    (rank:V_d I χ V) (sub:M.MemberSubset V X) (qV:M.mem Q V):
    ∀ D,M.MemberSubset D Q→M.mem D X :=
  fun D h=>sub D (v_subset_mem_l I rank qV h)

#print axioms zhu_window_generic_global
#print axioms zhu_window_rank_subsets
end UltimateL.RouteCol
