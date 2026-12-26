import ColumnZhuQueryElementary
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

include Z in
/-- Lift the actual source-window query to the actual upper inaccessible
window along its native elementary map. The same original whole-ground
small generic is used at both endpoints. Only low condition and natural
numbers are literally fixed; the high continuation packet moves to its
true target value along the original map. -/
theorem zhu_small_source_query_lift {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω χ V X Y c d R S j:M.Domain}
    (hw:M.IsOmega ω) (rv:V_d I χ V)
    (src:Smem_d I c X R) (dst:Smem_d I d Y S)
    (tx:M.TransitiveSet X) (ty:M.TransitiveSet Y)
    (ZX:(smdl_structure_l I (R:=R) src.1.2.1).Models ZF)
    (ZY:(smdl_structure_l I (R:=S) dst.1.2.1).Models ZF)
    (map:Smap_d I ω c d X Y j) (fix:∀a,M.mem a V→Rd_entry_d a a j)
    (q t σ w a τ b p:(smdl_structure_l I (R:=R) src.1.2.1).Domain)
    (qV:M.mem q.val V) (tV:M.mem t.val V) (wV:M.mem w.val V)
    (O:Cond_order_d (smdl_structure_l I (R:=R) src.1.2.1) q t q)
    {G:M.Domain→Prop} (gen:Generic_d M q.val t.val q.val G)
    (i:M.Domain→E.Domain) {x:E.Domain}
    (bg:G b.val) (pg:G p.val) (force:Qs_force_d φ q t σ w a τ b p)
    (named:Fn_value_d ZX (i ∘ Subtype.val) q t q w τ (G ∘ Subtype.val) x) :
    let A:=smdl_structure_l I (R:=R) src.1.2.1
    let C:=smdl_structure_l I (R:=S) dst.1.2.1
    ∃ f:A.Domain→C.Domain,Pe_d f∧(∀p,Rd_entry_d p.val (f p).val j)∧
      (f q).val=q.val∧(f t).val=t.val∧(f w).val=w.val∧
      Generic_d C (f q) (f t) (f q) (G ∘ Subtype.val)∧
      G (f b).val∧G (f p).val∧
      Qs_force_d φ (f q) (f t) (f σ) (f w) (f a) (f τ) (f b) (f p)∧
      Fn_value_d ZY (i ∘ Subtype.val) (f q) (f t) (f q) (f w) (f τ) (G ∘ Subtype.val) x := by
  dsimp only
  let A:=smdl_structure_l I (R:=R) src.1.2.1
  let C:=smdl_structure_l I (R:=S) dst.1.2.1
  obtain ⟨f,el,rows⟩:=map.project_l I Z hw src.1 dst.1
  have ffix (p:A.Domain) (h:M.mem p.val V):(f p).val=p.val:=
    map.1.1.1.2 _ _ _ (rows p) (fix p.val h)
  have fq:=ffix q qV
  have ft:=ffix t tV
  have fw:=ffix w wV
  have g:=gen.ground_pull_l (ZF.modelsKP ZX) Z.1 Subtype.val (fun _ _ eq=>Subtype.ext eq) (smem_full_l I src tx)
  have h:Generic_d C (f q) (f t) (f q) (G ∘ Subtype.val):=
    (show Generic_d M (f q).val (f t).val (f q).val G from by rw [fq,ft];exact gen).ground_pull_l
      (ZF.modelsKP ZY) Z.1 Subtype.val (fun _ _ eq=>Subtype.ext eq) (smem_full_l I dst ty)
  have acc p (hp:(G ∘ (Subtype.val:A.Domain→M.Domain)) p):(G ∘ (Subtype.val:C.Domain→M.Domain)) (f p):=by
    have pv:=v_transitive_l I rv q.val qV p.val (gen.proper p.val hp).1
    change G (f p).val
    rw [ffix p pv]; exact hp
  have covered (n:C.Domain) (hn:C.mem n (f w)):∃m,A.mem m w∧f m=n:=by
    have nw:M.mem n.val w.val:=fw ▸ (smem_member_l I dst.1 dst.2 n (f w)).mp hn
    let m:A.Domain:=⟨n.val,tx w.val w.property n.val nw⟩
    have mV:=v_transitive_l I rv w.val wV n.val nw
    exact ⟨m,(smem_member_l I src.1 src.2 m w).mpr nw,Subtype.ext (ffix m mV)⟩
  have fixed (p:A.Domain) (pw:A.mem p w): (i ∘ (Subtype.val:C.Domain→M.Domain)) (f p)=(i ∘ Subtype.val) p:=
    congrArg i (ffix p (v_transitive_l I rv w.val wV p.val ((smem_member_l I src.1 src.2 p w).mp pw)))
  exact ⟨f,el,rows,fq,ft,fw,h,acc b bg,acc p pg,zhu_force_iso ZX ZY hc f el force,
    named.elementary_l ZX ZY f el covered O g h acc fixed⟩

#print axioms zhu_small_source_query_lift
end UltimateL.RouteCol
